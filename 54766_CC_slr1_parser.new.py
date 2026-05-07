# ==============================================
# Name: Muammar Rayyan Malik
# SAP-ID: 54766
# Subject: Compiler Construction
#
# SLR(1) Parser Generator — Python/Tkinter
#
#==============================================

import tkinter as tk
from tkinter import ttk, messagebox, font as tkfont
import re
import math
from collections import deque, OrderedDict

# ─────────────────────────────────────────────────────────────────────────────
# COLOUR PALETTE
# ─────────────────────────────────────────────────────────────────────────────
BG_MAIN        = "#0a0c1a"
BG_SURFACE     = "#12142a"
BG_CARD        = "#181b36"
BG_INPUT       = "#0e1020"
ACCENT_PRIMARY = "#6c5ce7"
ACCENT_CYAN    = "#00cec9"
ACCENT_PINK    = "#fd79a8"
TEXT_PRI       = "#e6e8ff"
TEXT_SEC       = "#828cb4"
SUCCESS        = "#00f5a0"
ERROR_COL      = "#ff5f6d"
WARNING        = "#ffbe32"
BORDER_COL     = "#323764"
TABLE_HDR      = "#14162e"
TABLE_ALT      = "#161932"
TERMINAL_COLOR     = "#ffbe32"
NON_TERMINAL_COLOR = "#6cc0e7"
GRAD_START = "#4834d4"
GRAD_END   = "#00b4db"

# ─────────────────────────────────────────────────────────────────────────────
# 1. GRAMMAR
# ─────────────────────────────────────────────────────────────────────────────
class Production:
    def __init__(self, index, lhs, rhs):
        self.index = index
        self.lhs   = lhs
        self.rhs   = list(rhs)          # list of strings

    def __str__(self):
        rhs_str = " ".join(self.rhs) if self.rhs and self.rhs != ["ε"] else "ε"
        return f"{self.lhs} → {rhs_str}"


class Grammar:
    EPSILON  = "ε"
    EOF      = "$"
    AUGSTART = "S'"

    def __init__(self, text):
        self.terminals    = []
        self.nonterminals = []
        self.productions  = []
        self._first_cache  = {}
        self._follow_cache = None
        self._parse(text)

    def _parse(self, text):
        self.nonterminals.append(self.AUGSTART)
        parsed_lines = []

        for line in text.splitlines():
            line = line.strip()
            if not line:
                continue
            line = re.sub(r"-+>|=>|::=", "->", line)
            if "->" not in line:
                continue

            lhs, _, rhs_raw = line.partition("->")
            lhs = lhs.strip()
            # Add spaces around operators so they tokenise correctly
            rhs_raw = re.sub(r"([+*()\-$])", r" \1 ", rhs_raw)
            rhs_raw = re.sub(r"(?<=[A-Z])(?=[A-Za-z])|(?<=[a-z])(?=[A-Z])", " ", rhs_raw)

            parsed_lines.append((lhs, rhs_raw))
            if lhs not in self.nonterminals:
                self.nonterminals.append(lhs)

        if len(self.nonterminals) > 1:
            self.productions.append(Production(0, self.AUGSTART, [self.nonterminals[1]]))

        p_idx = 1
        for lhs, rhs_raw in parsed_lines:
            for alt in rhs_raw.split("|"):
                tokens = [t for t in alt.split() if t]
                if not tokens:
                    tokens = [self.EPSILON]
                self.productions.append(Production(p_idx, lhs, tokens))
                p_idx += 1
                for tok in tokens:
                    if tok not in self.nonterminals and tok != self.EPSILON and tok not in self.terminals:
                        self.terminals.append(tok)

        self.terminals.append(self.EOF)

    def first(self, symbol):
        if symbol in self._first_cache:
            return self._first_cache[symbol]
        result = set()
        self._first_cache[symbol] = result

        if symbol in self.terminals or symbol == self.EOF:
            result.add(symbol)
            return result
        if symbol == self.EPSILON:
            result.add(self.EPSILON)
            return result

        for p in self.productions:
            if p.lhs != symbol:
                continue
            if not p.rhs or p.rhs == [self.EPSILON]:
                result.add(self.EPSILON)
                continue
            for s in p.rhs:
                fs = self.first(s)
                result.update(fs - {self.EPSILON})
                if self.EPSILON not in fs:
                    break
                if s == p.rhs[-1]:
                    result.add(self.EPSILON)
        return result

    def first_of_sequence(self, seq):
        result = set()
        if not seq or seq == [self.EPSILON]:
            result.add(self.EPSILON)
            return result
        for s in seq:
            fs = self.first(s)
            result.update(fs - {self.EPSILON})
            if self.EPSILON not in fs:
                return result
        result.add(self.EPSILON)
        return result

    def get_follow_sets(self):
        if self._follow_cache is not None:
            return self._follow_cache
        follow = {nt: set() for nt in self.nonterminals}
        follow[self.AUGSTART].add(self.EOF)

        changed = True
        while changed:
            changed = False
            for p in self.productions:
                for i, B in enumerate(p.rhs):
                    if B not in self.nonterminals:
                        continue
                    beta   = p.rhs[i+1:]
                    f_beta = self.first_of_sequence(beta) if beta else {self.EPSILON}
                    before = len(follow[B])
                    follow[B].update(f_beta - {self.EPSILON})
                    if self.EPSILON in f_beta:
                        follow[B].update(follow[p.lhs])
                    if len(follow[B]) != before:
                        changed = True
        self._follow_cache = follow
        return follow


# ─────────────────────────────────────────────────────────────────────────────
# 2. LEXER
# ─────────────────────────────────────────────────────────────────────────────
class TokenError(Exception):
    pass


def tokenise(input_str, grammar):
    tokens = []
    valid  = sorted([t for t in grammar.terminals if t != Grammar.EOF], key=len, reverse=True)
    i      = 0
    while i < len(input_str):
        if input_str[i].isspace() or input_str[i] == "$":
            i += 1
            continue
        matched = False
        for t in valid:
            if input_str.startswith(t, i):
                tokens.append(t)
                i += len(t)
                matched = True
                break
        if not matched:
            raise TokenError(f"Unrecognised character at index {i}: '{input_str[i]}'")
    tokens.append(Grammar.EOF)
    return tokens


# ─────────────────────────────────────────────────────────────────────────────
# 3. LR(0) ITEM
# ─────────────────────────────────────────────────────────────────────────────
class LR0Item:
    __slots__ = ("production", "dot")

    def __init__(self, production, dot):
        self.production = production
        self.dot        = dot

    def symbol_after_dot(self):
        if self.dot >= len(self.production.rhs) or self.production.rhs[0] == Grammar.EPSILON:
            return None
        return self.production.rhs[self.dot]

    def is_complete(self):
        return self.dot >= len(self.production.rhs) or self.production.rhs[0] == Grammar.EPSILON

    def advance(self):
        return LR0Item(self.production, self.dot + 1)

    def __eq__(self, other):
        return isinstance(other, LR0Item) and self.production.index == other.production.index and self.dot == other.dot

    def __hash__(self):
        return hash((self.production.index, self.dot))

    def __str__(self):
        if self.production.rhs[0] == Grammar.EPSILON:
            return f"{self.production.lhs} → •"
        rhs = list(self.production.rhs)
        rhs.insert(self.dot, "•")
        return f"{self.production.lhs} → {' '.join(rhs)}"


# ─────────────────────────────────────────────────────────────────────────────
# 4. DFA BUILDER
# ─────────────────────────────────────────────────────────────────────────────
class DFABuilder:
    def __init__(self, grammar):
        self.grammar     = grammar
        self.states      = []           # list of frozenset(LR0Item)
        self.transitions = []           # list of dict {symbol: state_index}
        self._build()

    def closure(self, items):
        result = set(items)
        queue  = deque(items)
        while queue:
            item = queue.popleft()
            sym  = item.symbol_after_dot()
            if sym is None or sym not in self.grammar.nonterminals:
                continue
            for p in self.grammar.productions:
                if p.lhs != sym:
                    continue
                new_item = LR0Item(p, 0)
                if new_item not in result:
                    result.add(new_item)
                    queue.append(new_item)
        return frozenset(result)

    def goto(self, state, symbol):
        kernel = {item.advance() for item in state if item.symbol_after_dot() == symbol}
        return self.closure(kernel) if kernel else frozenset()

    def _build(self):
        if not self.grammar.productions:
            return
        initial = self.closure({LR0Item(self.grammar.productions[0], 0)})
        self.states.append(initial)
        self.transitions.append({})
        worklist = deque([0])

        while worklist:
            idx   = worklist.popleft()
            state = self.states[idx]
            symbols = {item.symbol_after_dot() for item in state if item.symbol_after_dot() is not None}

            for sym in symbols:
                nxt     = self.goto(state, sym)
                nxt_idx = self._index_of(nxt)
                if nxt_idx == -1:
                    nxt_idx = len(self.states)
                    self.states.append(nxt)
                    self.transitions.append({})
                    worklist.append(nxt_idx)
                self.transitions[idx][sym] = nxt_idx

    def _index_of(self, candidate):
        for i, s in enumerate(self.states):
            if s == candidate:
                return i
        return -1


# ─────────────────────────────────────────────────────────────────────────────
# 5. SLR(1) TABLE
# ─────────────────────────────────────────────────────────────────────────────
CONFLICT = "CONFLICT"

class SLR1Table:
    def __init__(self, grammar, dfa):
        self.grammar    = grammar
        self.dfa        = dfa
        self.follow     = grammar.get_follow_sets()
        self.action     = {}   # {state: {terminal: action_str}}
        self.goto_table = {}   # {state: {nt: state_idx}}
        self.conflicts  = []
        self._build()

    def _build(self):
        n = len(self.dfa.states)
        for i in range(n):
            self.action[i]     = {t: "" for t in self.grammar.terminals}
            self.goto_table[i] = {nt: -1 for nt in self.grammar.nonterminals}

        for i, state in enumerate(self.dfa.states):
            for item in state:
                sym = item.symbol_after_dot()
                if sym is not None:
                    target = self.dfa.transitions[i].get(sym)
                    if target is None:
                        continue
                    if sym in self.grammar.terminals:
                        self._set_action(i, sym, f"s{target}")
                    elif sym in self.grammar.nonterminals:
                        self.goto_table[i][sym] = target
                else:
                    if item.production.lhs == Grammar.AUGSTART:
                        self._set_action(i, Grammar.EOF, "acc")
                    else:
                        for t in self.follow.get(item.production.lhs, set()):
                            self._set_action(i, t, f"r{item.production.index}")

    def _set_action(self, state, terminal, value):
        existing = self.action[state].get(terminal, "")
        if not existing:
            self.action[state][terminal] = value
        elif existing != value:
            self.conflicts.append(f"Conflict at state {state} on '{terminal}': {existing} vs {value}")
            self.action[state][terminal] = CONFLICT

    def action_at(self, state, terminal):
        return self.action.get(state, {}).get(terminal, "")

    def goto_at(self, state, nt):
        return self.goto_table.get(state, {}).get(nt, -1)

    def num_states(self):
        return len(self.dfa.states)


# ─────────────────────────────────────────────────────────────────────────────
# 6. PARSER ENGINE
# ─────────────────────────────────────────────────────────────────────────────
class Step:
    def __init__(self, stack, input_str, action):
        self.stack     = stack
        self.input_str = input_str
        self.action    = action


class ParserEngine:
    def __init__(self, grammar, table):
        self.grammar = grammar
        self.table   = table

    def parse(self, tokens):
        steps       = []
        state_stack  = [0]
        symbol_stack = []
        inp          = list(tokens)
        if not inp or inp[-1] != Grammar.EOF:
            inp.append(Grammar.EOF)
        ip = 0

        while True:
            if not state_stack:
                break
            state     = state_stack[-1]
            lookahead = inp[ip]
            stack_str = self._stack_str(state_stack, symbol_stack)
            input_str = " ".join(inp[ip:])
            act       = self.table.action_at(state, lookahead)

            if not act:
                steps.append(Step(stack_str, input_str, f"ERROR – no action for '{lookahead}'"))
                break
            if act == "acc":
                steps.append(Step(stack_str, input_str, "ACCEPT ✔"))
                break
            if act == CONFLICT:
                steps.append(Step(stack_str, input_str, "ERROR – grammar conflict"))
                break
            if act.startswith("s"):
                next_state = int(act[1:])
                steps.append(Step(stack_str, input_str, f"Shift  → state {next_state}"))
                symbol_stack.append(lookahead)
                state_stack.append(next_state)
                ip += 1
            elif act.startswith("r"):
                prod_idx = int(act[1:])
                prod     = self.grammar.productions[prod_idx]
                steps.append(Step(stack_str, input_str, f"Reduce by  {prod}"))
                pop_count = 0 if prod.rhs == [Grammar.EPSILON] else len(prod.rhs)
                for _ in range(pop_count):
                    state_stack.pop()
                    symbol_stack.pop()
                top      = state_stack[-1]
                go_to    = self.table.goto_at(top, prod.lhs)
                if go_to == -1:
                    steps.append(Step(self._stack_str(state_stack, symbol_stack), input_str,
                                      f"ERROR – GOTO undefined for {prod.lhs}"))
                    break
                symbol_stack.append(prod.lhs)
                state_stack.append(go_to)
        return steps

    @staticmethod
    def _stack_str(states, symbols):
        parts = [str(states[0])]
        for sym, st in zip(symbols, states[1:]):
            parts.extend([sym, str(st)])
        return " ".join(parts)


# ─────────────────────────────────────────────────────────────────────────────
# 7. DFA CANVAS WIDGET
# ─────────────────────────────────────────────────────────────────────────────
class DFACanvas(tk.Canvas):
    NODE_W     = 185
    NODE_H_PAD = 14
    ROW_H      = 20
    H_GAP      = 160
    V_GAP      = 110
    COLS       = 3

    def __init__(self, master, dfa, **kw):
        super().__init__(master, bg=BG_MAIN, highlightthickness=0, **kw)
        self.dfa          = dfa
        self.node_rects   = []   # [(x, y, w, h), ...]
        self.drag_idx     = -1
        self.drag_ox      = 0
        self.drag_oy      = 0
        self.hovered      = -1

        self._compute_layout()
        self._draw()

        self.bind("<ButtonPress-1>",   self._on_press)
        self.bind("<B1-Motion>",       self._on_drag)
        self.bind("<ButtonRelease-1>", self._on_release)
        self.bind("<Motion>",          self._on_motion)

    def _node_height(self, idx):
        items = len(self.dfa.states[idx])
        return self.NODE_H_PAD * 2 + self.ROW_H + items * self.ROW_H

    def _compute_layout(self):
        self.node_rects = []
        for i in range(len(self.dfa.states)):
            col = i % self.COLS
            row = i // self.COLS
            h   = self._node_height(i)
            x   = 30 + col * (self.NODE_W + self.H_GAP)
            y   = 30 + row * (h + self.V_GAP)
            self.node_rects.append([x, y, self.NODE_W, h])
        self._update_scroll()

    def _update_scroll(self):
        if not self.node_rects:
            return
        max_x = max(r[0] + r[2] for r in self.node_rects) + 160
        max_y = max(r[1] + r[3] for r in self.node_rects) + 160
        self.config(scrollregion=(0, 0, max_x, max_y))
        self.config(width=min(max_x, 1200), height=min(max_y, 700))

    # ── drawing ──────────────────────────────────────────────────────────────
    def _draw(self):
        self.delete("all")
        self._draw_arrows()
        for i in range(len(self.dfa.states)):
            self._draw_state(i)

    def _state_border_color(self, idx):
        is_accept  = any(it.production.lhs == Grammar.AUGSTART and it.is_complete() for it in self.dfa.states[idx])
        is_reduce  = any(it.is_complete() and it.production.lhs != Grammar.AUGSTART for it in self.dfa.states[idx])
        if is_accept: return "#00c864"
        if is_reduce: return "#dc8232"
        return "#007acc"

    def _draw_state(self, idx):
        x, y, w, h = self.node_rects[idx]
        bc  = self._state_border_color(idx)
        hov = (idx == self.hovered or idx == self.drag_idx)

        # Shadow
        self.create_rectangle(x+5, y+5, x+w+5, y+h+5, fill="#111111", outline="", tags="state")

        # Body
        self.create_rectangle(x, y, x+w, y+h, fill=BG_CARD, outline=bc,
                               width=2.5 if hov else 1.8, tags="state")

        # Header
        dot_char = "●"
        self.create_text(x + self.NODE_H_PAD, y + self.NODE_H_PAD + 4,
                         text=dot_char, fill=bc, font=("Segoe UI", 10, "bold"),
                         anchor="nw", tags="state")
        self.create_text(x + self.NODE_H_PAD + 18, y + self.NODE_H_PAD + 4,
                         text=f"State {idx}", fill="white",
                         font=("Segoe UI", 11, "bold"), anchor="nw", tags="state")

        # Separator
        sep_y = y + self.ROW_H + self.NODE_H_PAD
        self.create_line(x+6, sep_y, x+w-6, sep_y, fill=bc, width=1, tags="state")

        # Items
        line_y = sep_y + self.ROW_H - 2
        for item in self.dfa.states[idx]:
            txt = str(item)
            if len(txt) > 26:
                txt = txt[:25] + "…"
            self.create_text(x + self.NODE_H_PAD, line_y,
                             text=txt, fill="#c8d2f0",
                             font=("Courier New", 10), anchor="nw", tags="state")
            line_y += self.ROW_H

    def _draw_arrows(self):
        for frm in range(len(self.dfa.states)):
            for label, to in self.dfa.transitions[frm].items():
                self._draw_arrow(frm, to, label)

    def _center(self, idx):
        x, y, w, h = self.node_rects[idx]
        return x + w/2, y + h/2

    def _edge_point(self, frm, to):
        x, y, w, h = self.node_rects[frm]
        cx1, cy1   = x + w/2, y + h/2
        cx2, cy2   = self._center(to)
        dx, dy     = cx2 - cx1, cy2 - cy1
        dist = math.hypot(dx, dy)
        if dist == 0:
            return cx1, cy1
        ux, uy = dx/dist, dy/dist
        tx = (w/2) / abs(ux) if ux != 0 else float("inf")
        ty = (h/2) / abs(uy) if uy != 0 else float("inf")
        t  = min(tx, ty)
        return cx1 + ux*t, cy1 + uy*t

    def _draw_arrow(self, frm, to, label):
        is_terminal = label in self.dfa.grammar.terminals
        color       = TERMINAL_COLOR if is_terminal else NON_TERMINAL_COLOR

        if frm == to:
            x, y, w, h = self.node_rects[frm]
            cx = x + w/2
            top_y = y
            r = 22
            self.create_oval(cx-r, top_y-r*2, cx+r, top_y, outline=color, width=1.8, tags="arrow")
            self._draw_label(cx + r + 4, top_y - r, label, color)
            return

        sx, sy = self._edge_point(frm, to)
        ex, ey = self._edge_point(to, frm)
        mx, my = (sx+ex)/2, (sy+ey)/2
        dx, dy = ex-sx, ey-sy
        dist   = math.hypot(dx, dy)
        if dist == 0:
            return
        nx, ny = -dy/dist, dx/dist
        offset = 90 if dist > 300 else 45
        if frm > to:
            offset = -offset
        cx_, cy_ = mx + nx*offset, my + ny*offset

        # Bezier via many line segments
        pts = []
        for t in [i/20 for i in range(21)]:
            bx = (1-t)**2*sx + 2*(1-t)*t*cx_ + t**2*ex
            by = (1-t)**2*sy + 2*(1-t)*t*cy_ + t**2*ey
            pts.extend([bx, by])
        if len(pts) >= 4:
            self.create_line(*pts, fill=color, width=1.8, smooth=True, tags="arrow")

        # Arrow head
        angle = math.atan2(ey - cy_, ex - cx_)
        self._draw_arrowhead(ex, ey, angle, color)

        lx = 0.25*sx + 0.5*cx_ + 0.25*ex
        ly = 0.25*sy + 0.5*cy_ + 0.25*ey - 5
        self._draw_label(lx, ly, label, color)

    def _draw_label(self, x, y, text, color):
        self.create_text(x, y, text=text, fill=color,
                         font=("Segoe UI", 10, "bold"), tags="arrow")

    def _draw_arrowhead(self, x, y, angle, color):
        size = 10
        pts  = [
            x, y,
            x - size*math.cos(angle-0.4), y - size*math.sin(angle-0.4),
            x - size*math.cos(angle+0.4), y - size*math.sin(angle+0.4),
        ]
        self.create_polygon(*pts, fill=color, tags="arrow")

    # ── mouse events ─────────────────────────────────────────────────────────
    def _hit(self, ev_x, ev_y):
        cx = self.canvasx(ev_x)
        cy = self.canvasy(ev_y)
        for i in range(len(self.node_rects)-1, -1, -1):
            x, y, w, h = self.node_rects[i]
            if x <= cx <= x+w and y <= cy <= y+h:
                return i
        return -1

    def _on_press(self, ev):
        idx = self._hit(ev.x, ev.y)
        if idx != -1:
            self.drag_idx = idx
            x, y = self.node_rects[idx][:2]
            self.drag_ox  = self.canvasx(ev.x) - x
            self.drag_oy  = self.canvasy(ev.y) - y
            self.config(cursor="fleur")

    def _on_drag(self, ev):
        if self.drag_idx == -1:
            return
        nx = max(10, self.canvasx(ev.x) - self.drag_ox)
        ny = max(10, self.canvasy(ev.y) - self.drag_oy)
        self.node_rects[self.drag_idx][0] = nx
        self.node_rects[self.drag_idx][1] = ny
        self._update_scroll()
        self._draw()

    def _on_release(self, ev):
        self.drag_idx = -1
        self.config(cursor="")

    def _on_motion(self, ev):
        idx = self._hit(ev.x, ev.y)
        if idx != self.hovered:
            self.hovered = idx
            self.config(cursor="hand2" if idx != -1 else "")
            self._draw()


# ─────────────────────────────────────────────────────────────────────────────
# 8. MAIN GUI
# ─────────────────────────────────────────────────────────────────────────────
class MainGUI(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("SLR(1) Parser — Compiler Construction")
        self.configure(bg=BG_MAIN)
        self.geometry("1300x880")
        self.minsize(1050, 720)

        self.grammar  = None
        self.dfa      = None
        self.slr      = None
        self.engine   = None

        self._build_ui()
        self.mainloop()

    # ── top-level layout ─────────────────────────────────────────────────────
    def _build_ui(self):
        self._build_titlebar()

        self.main_frame = tk.Frame(self, bg=BG_MAIN)
        self.main_frame.pack(fill="both", expand=True)

        self.input_screen   = self._build_input_screen()
        self.results_screen = self._build_results_screen()

        self._show_input()

    def _show_input(self):
        self.results_screen.pack_forget()
        self.input_screen.pack(fill="both", expand=True)

    def _show_results(self):
        self.input_screen.pack_forget()
        self.results_screen.pack(fill="both", expand=True)

    # ── title bar ────────────────────────────────────────────────────────────
    def _build_titlebar(self):
        bar = tk.Frame(self, bg=GRAD_START, height=68)
        bar.pack(fill="x")
        bar.pack_propagate(False)

        left = tk.Frame(bar, bg=GRAD_START)
        left.pack(side="left", padx=25)

        tk.Label(left, text="⊠", font=("Segoe UI Symbol", 26), fg="#ccccff",
                 bg=GRAD_START).pack(side="left", padx=(0, 10))

        stack = tk.Frame(left, bg=GRAD_START)
        stack.pack(side="left")
        tk.Label(stack, text="SLR(1) Parser Generator", font=("Segoe UI", 16, "bold"),
                 fg="white", bg=GRAD_START).pack(anchor="w")
        tk.Label(stack, text="Compiler Construction — Final Project",
                 font=("Segoe UI", 10), fg="#aaaacc", bg=GRAD_START).pack(anchor="w")

        tk.Label(bar, text="  v1.0  ", font=("Segoe UI", 11, "bold"),
                 fg=GRAD_START, bg="#f0f0f0").pack(side="right", padx=25, pady=18)

    # ── input screen ─────────────────────────────────────────────────────────
    def _build_input_screen(self):
        bg = tk.Frame(self.main_frame, bg=BG_MAIN)
        bg.columnconfigure(0, weight=1)
        bg.rowconfigure(0, weight=1)

        # Card — grows with window instead of fixed 510px height
        card = tk.Frame(bg, bg=BG_CARD, bd=0, relief="flat",
                        highlightbackground=ACCENT_PRIMARY, highlightthickness=2)
        card.grid(row=0, column=0, padx=120, pady=40, sticky="nsew")

        inner = tk.Frame(card, bg=BG_CARD)
        inner.pack(fill="both", expand=True, padx=35, pady=24)

        # Header
        tk.Label(inner, text="Enter Grammar Productions",
                 font=("Segoe UI", 18, "bold"), fg=TEXT_PRI, bg=BG_CARD).pack()
        tk.Label(inner,
                 text="Format: S -> A B  |  one production per line  |  first rule = start symbol",
                 font=("Segoe UI", 11), fg=TEXT_SEC, bg=BG_CARD).pack(pady=(4, 0))

        dots = tk.Frame(inner, bg=BG_CARD)
        dots.pack(pady=5)
        for c in [ACCENT_PRIMARY, ACCENT_CYAN, ACCENT_PINK]:
            tk.Label(dots, text="\u25cf", font=("Segoe UI", 8), fg=c,
                     bg=BG_CARD).pack(side="left", padx=3)

        # ── GENERATE BUTTON — placed BEFORE text area so it's never clipped ──
        gen_btn = tk.Button(inner,
                            text="\u2699   Generate Automaton & Parsing Table",
                            font=("Segoe UI", 14, "bold"),
                            fg="white", bg=ACCENT_PRIMARY,
                            activeforeground="white", activebackground=GRAD_START,
                            relief="flat", cursor="hand2", bd=0,
                            padx=20, pady=14,
                            command=self._generate)
        gen_btn.pack(fill="x", pady=(0, 10))
        gen_btn.bind("<Enter>", lambda e: gen_btn.config(bg=GRAD_START))
        gen_btn.bind("<Leave>", lambda e: gen_btn.config(bg=ACCENT_PRIMARY))

        # Text area (fills remaining space)
        ta_frame = tk.Frame(inner, bg=BG_INPUT,
                            highlightbackground=BORDER_COL, highlightthickness=1)
        ta_frame.pack(fill="both", expand=True, pady=(0, 6))

        ta_scroll = tk.Scrollbar(ta_frame)
        ta_scroll.pack(side="right", fill="y")

        self.grammar_input = tk.Text(ta_frame, font=("Courier New", 13), bg=BG_INPUT,
                                     fg=ACCENT_CYAN, insertbackground=ACCENT_PRIMARY,
                                     relief="flat", wrap="none", bd=0,
                                     yscrollcommand=ta_scroll.set)
        self.grammar_input.pack(fill="both", expand=True, padx=4, pady=4)
        ta_scroll.config(command=self.grammar_input.yview)

        # Example bar
        ex_bar = tk.Frame(inner, bg=BG_CARD)
        ex_bar.pack(fill="x", pady=(2, 0))
        tk.Label(ex_bar, text="Quick example:", font=("Segoe UI", 10),
                 fg=TEXT_SEC, bg=BG_CARD).pack(side="left")
        tk.Button(ex_bar, text="E->E+T|T / T->T*F|F / F->(E)|id",
                  font=("Segoe UI", 9), fg=TEXT_SEC, bg=BORDER_COL,
                  activeforeground=TEXT_PRI, activebackground=BORDER_COL,
                  relief="flat", cursor="hand2", bd=0, padx=8, pady=3,
                  command=self._load_example).pack(side="left", padx=8)

        return bg


    def _load_example(self):
        self.grammar_input.delete("1.0", "end")
        self.grammar_input.insert("1.0", "E -> E + T | T\nT -> T * F | F\nF -> ( E ) | id")

    # ── results screen ───────────────────────────────────────────────────────
    def _build_results_screen(self):
        panel = tk.Frame(self.main_frame, bg=BG_MAIN)

        # Tab bar
        tab_bar = tk.Frame(panel, bg=BG_SURFACE, height=50)
        tab_bar.pack(fill="x")
        tab_bar.pack_propagate(False)

        self.dfa_tab_btn   = self._make_tab_btn(tab_bar, "✦  DFA Diagram")
        self.table_tab_btn = self._make_tab_btn(tab_bar, "▦  Parsing Table")

        self.dfa_tab_btn.pack(side="left")
        self.table_tab_btn.pack(side="left")

        self.dfa_tab_btn.config(  command=lambda: self._switch_tab("DFA"))
        self.table_tab_btn.config(command=lambda: self._switch_tab("TABLE"))

        # Tab content container
        self.tab_content = tk.Frame(panel, bg=BG_MAIN)
        self.tab_content.pack(fill="both", expand=True)

        # Sidebar + main area
        self.results_area = tk.Frame(self.tab_content, bg=BG_MAIN)
        self.results_area.pack(fill="both", expand=True)

        self.sidebar_frame = tk.Frame(self.results_area, bg=BG_SURFACE, width=265)
        self.sidebar_frame.pack(side="left", fill="y")
        self.sidebar_frame.pack_propagate(False)

        self.view_frame = tk.Frame(self.results_area, bg=BG_MAIN)
        self.view_frame.pack(side="left", fill="both", expand=True)

        # DFA and Table frames (swapped by _switch_tab)
        self.dfa_frame   = tk.Frame(self.view_frame, bg=BG_MAIN)
        self.table_frame = tk.Frame(self.view_frame, bg=BG_MAIN)

        # Bottom bar
        self._build_bottom_bar(panel)

        return panel

    def _make_tab_btn(self, parent, text):
        return tk.Button(parent, text=text, font=("Segoe UI", 13, "bold"),
                         fg=TEXT_SEC, bg=BG_SURFACE, activeforeground="white",
                         activebackground=BG_MAIN, relief="flat", bd=0,
                         cursor="hand2", padx=28, pady=14)

    def _switch_tab(self, which):
        self.dfa_frame.pack_forget()
        self.table_frame.pack_forget()
        if which == "DFA":
            self.dfa_frame.pack(fill="both", expand=True)
            self.dfa_tab_btn.config(fg="white", bg=BG_MAIN,
                                    relief="groove" if True else "flat")
            self.table_tab_btn.config(fg=TEXT_SEC, bg=BG_SURFACE, relief="flat")
        else:
            self.table_frame.pack(fill="both", expand=True)
            self.table_tab_btn.config(fg="white", bg=BG_MAIN, relief="groove")
            self.dfa_tab_btn.config(fg=TEXT_SEC, bg=BG_SURFACE, relief="flat")

    def _build_bottom_bar(self, parent):
        bar = tk.Frame(parent, bg=BG_SURFACE, height=54)
        bar.pack(fill="x", side="bottom")
        bar.pack_propagate(False)

        left = tk.Frame(bar, bg=BG_SURFACE)
        left.pack(side="left", padx=22, fill="y")

        tk.Label(left, text="Test String", font=("Segoe UI", 12, "bold"),
                 fg=TEXT_SEC, bg=BG_SURFACE).pack(side="left", padx=(0, 8))

        self.test_input = tk.Entry(left, font=("Courier New", 12), bg=BG_INPUT,
                                   fg=TEXT_PRI, insertbackground=ACCENT_CYAN,
                                   relief="flat", width=26,
                                   highlightbackground=BORDER_COL, highlightthickness=1)
        self.test_input.pack(side="left", ipady=5)
        self.test_input.bind("<Return>", lambda e: self._run_parse())

        tk.Button(left, text="  ▶  Parse  ", font=("Segoe UI", 11, "bold"),
                  fg="white", bg=ACCENT_PRIMARY, activebackground=GRAD_END,
                  relief="flat", cursor="hand2", bd=0, padx=8, pady=5,
                  command=self._run_parse).pack(side="left", padx=8)

        self.result_lbl = tk.Label(left, text="  ", font=("Segoe UI", 12, "bold"),
                                   fg=TEXT_PRI, bg=BG_SURFACE)
        self.result_lbl.pack(side="left")

        tk.Button(bar, text="  ✎  Edit Grammar  ", font=("Segoe UI", 11, "bold"),
                  fg=TEXT_SEC, bg=BORDER_COL, activeforeground=TEXT_PRI,
                  activebackground=BORDER_COL, relief="flat", cursor="hand2",
                  bd=0, padx=12, pady=6, command=self._back_to_input).pack(
                  side="right", padx=22, pady=10)

    def _back_to_input(self):
        self.result_lbl.config(text="  ", fg=TEXT_PRI)
        self.test_input.delete(0, "end")
        self._show_input()

    # ── generate ─────────────────────────────────────────────────────────────
    def _generate(self):
        raw = self.grammar_input.get("1.0", "end").strip()
        if not raw:
            messagebox.showwarning("Empty Input", "Please enter grammar productions first.")
            return
        try:
            self.grammar = Grammar(raw)
            self.dfa     = DFABuilder(self.grammar)
            self.slr     = SLR1Table(self.grammar, self.dfa)
            self.engine  = ParserEngine(self.grammar, self.slr)
        except Exception as ex:
            messagebox.showerror("Syntax Error", f"Error building grammar:\n{ex}")
            return

        self._populate_sidebar()
        self._populate_dfa_tab()
        self._populate_table_tab()
        self._switch_tab("DFA")
        self._show_results()

        if self.slr.conflicts:
            messagebox.showwarning("Conflicts Detected",
                                   f"Grammar compiled with {len(self.slr.conflicts)} conflict(s).")

    # ── sidebar ───────────────────────────────────────────────────────────────
    def _populate_sidebar(self):
        for w in self.sidebar_frame.winfo_children():
            w.destroy()

        inner = tk.Frame(self.sidebar_frame, bg=BG_SURFACE)
        inner.pack(fill="both", expand=True, padx=18, pady=22)

        # Grammar card
        gcard = tk.LabelFrame(inner, text="⟨ Input Grammar ⟩",
                               font=("Segoe UI", 10, "bold"), fg=ACCENT_PRIMARY,
                               bg=BG_CARD, bd=1, relief="solid",
                               highlightbackground=ACCENT_PRIMARY)
        gcard.pack(fill="x", pady=(0, 12))
        gb = tk.Text(gcard, font=("Courier New", 11), bg=BG_INPUT, fg=ACCENT_CYAN,
                     relief="flat", height=5, state="normal", wrap="none")
        gb.insert("1.0", self.grammar_input.get("1.0", "end").strip())
        gb.config(state="disabled")
        gb.pack(fill="both", expand=True, padx=6, pady=6)

        # Legend
        leg = tk.LabelFrame(inner, text="Color Legend",
                             font=("Segoe UI", 10, "bold"), fg=TEXT_PRI,
                             bg=BG_CARD, bd=1, relief="solid",
                             highlightbackground=BORDER_COL)
        leg.pack(fill="x", pady=(0, 12))
        self._legend_row(leg, "Terminals",     TERMINAL_COLOR,     ", ".join(self.grammar.terminals))
        self._legend_row(leg, "Non-Terminals", NON_TERMINAL_COLOR, ", ".join(self.grammar.nonterminals))

        # Stats
        stats = tk.LabelFrame(inner, text="Stats",
                               font=("Segoe UI", 10, "bold"), fg=TEXT_PRI,
                               bg=BG_CARD, bd=1, relief="solid",
                               highlightbackground=BORDER_COL)
        stats.pack(fill="x")
        sg = tk.Frame(stats, bg=BG_CARD)
        sg.pack(fill="x", padx=10, pady=8)
        conflicts = len(self.slr.conflicts)
        cells = [
            (str(len(self.dfa.states)),          "States",     ACCENT_CYAN),
            (str(len(self.grammar.terminals)),   "Terminals",  TERMINAL_COLOR),
            (str(len(self.grammar.nonterminals)),"Non-Terms",  NON_TERMINAL_COLOR),
            (str(conflicts),                     "Conflicts",  ERROR_COL if conflicts else SUCCESS),
        ]
        for i, (num, label, color) in enumerate(cells):
            cell = tk.Frame(sg, bg=BG_CARD)
            cell.grid(row=i//2, column=i%2, sticky="w", padx=6, pady=2)
            tk.Label(cell, text=num,   font=("Segoe UI", 18, "bold"), fg=color, bg=BG_CARD).pack(anchor="w")
            tk.Label(cell, text=label, font=("Segoe UI",  9),          fg=TEXT_SEC, bg=BG_CARD).pack(anchor="w")

    def _legend_row(self, parent, label, color, values):
        row = tk.Frame(parent, bg=BG_CARD)
        row.pack(fill="x", padx=8, pady=3)
        tk.Label(row, text="●", font=("Segoe UI", 8), fg=color, bg=BG_CARD).pack(side="left")
        tk.Label(row, text=label, font=("Segoe UI", 10, "bold"), fg=color, bg=BG_CARD).pack(side="left", padx=3)
        tk.Label(row, text=values, font=("Courier New", 9), fg=TEXT_SEC, bg=BG_CARD,
                 wraplength=190, justify="left").pack(side="left")

    # ── DFA tab ───────────────────────────────────────────────────────────────
    def _populate_dfa_tab(self):
        for w in self.dfa_frame.winfo_children():
            w.destroy()

        # Info strip
        strip = tk.Frame(self.dfa_frame, bg=BG_SURFACE)
        strip.pack(fill="x")
        for text, color in [
            ("● Shift State",       "#007acc"),
            ("● Reduce State",      "#dc8232"),
            ("● Accept State",      "#00c864"),
            ("—  Terminal trans",   TERMINAL_COLOR),
            ("—  Non-term trans",   NON_TERMINAL_COLOR),
            ("  ⋮  Drag to rearrange", TEXT_SEC),
        ]:
            tk.Label(strip, text=text, font=("Segoe UI", 10),
                     fg=color, bg=BG_SURFACE).pack(side="left", padx=10, pady=6)

        # Scrollable canvas
        wrap = tk.Frame(self.dfa_frame, bg=BG_MAIN)
        wrap.pack(fill="both", expand=True)

        hbar = tk.Scrollbar(wrap, orient="horizontal")
        vbar = tk.Scrollbar(wrap, orient="vertical")

        dfa_canvas = DFACanvas(wrap, self.dfa,
                               xscrollcommand=hbar.set,
                               yscrollcommand=vbar.set)
        hbar.config(command=dfa_canvas.xview)
        vbar.config(command=dfa_canvas.yview)

        hbar.pack(side="bottom", fill="x")
        vbar.pack(side="right", fill="y")
        dfa_canvas.pack(fill="both", expand=True)

    # ── Parsing Table tab ────────────────────────────────────────────────────
    def _populate_table_tab(self):
        for w in self.table_frame.winfo_children():
            w.destroy()

        # Header strip
        strip = tk.Frame(self.table_frame, bg=BG_SURFACE)
        strip.pack(fill="x")
        tk.Label(strip, text="SLR(1) Parsing Table",
                 font=("Segoe UI", 14, "bold"), fg=TEXT_PRI, bg=BG_SURFACE).pack(side="left", padx=16, pady=8)
        for text, color in [("sN=Shift", "#4cc864"), ("rN=Reduce","#ffa532"),
                             ("acc=Accept", SUCCESS), ("N=Goto", NON_TERMINAL_COLOR)]:
            tk.Label(strip, text=f"  {text}", font=("Segoe UI", 10),
                     fg=color, bg=BG_SURFACE).pack(side="left")

        # Build columns
        terminals = self.grammar.terminals
        nts       = [nt for nt in self.grammar.nonterminals if nt != Grammar.AUGSTART]
        cols      = ["State"] + terminals + nts

        # Treeview
        style = ttk.Style(self)
        style.theme_use("default")
        style.configure("SLR.Treeview",
                        background=BG_MAIN, foreground=TEXT_PRI,
                        fieldbackground=BG_MAIN, font=("Courier New", 12),
                        rowheight=34)
        style.configure("SLR.Treeview.Heading",
                        background=TABLE_HDR, foreground=TEXT_PRI,
                        font=("Segoe UI", 11, "bold"), relief="flat")
        style.map("SLR.Treeview", background=[("selected", "#3d3580")])

        wrap = tk.Frame(self.table_frame, bg=BG_MAIN)
        wrap.pack(fill="both", expand=True)

        vsb = ttk.Scrollbar(wrap, orient="vertical")
        hsb = ttk.Scrollbar(wrap, orient="horizontal")

        tv  = ttk.Treeview(wrap, columns=cols, show="headings",
                           style="SLR.Treeview",
                           yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        vsb.config(command=tv.yview)
        hsb.config(command=tv.xview)

        vsb.pack(side="right", fill="y")
        hsb.pack(side="bottom", fill="x")
        tv.pack(fill="both", expand=True)

        for col in cols:
            tv.heading(col, text=col)
            tv.column(col, width=80 if col != "State" else 60, anchor="center", stretch=True)

        # Populate rows
        for s in range(self.slr.num_states()):
            row = [str(s)]
            for t in terminals:
                row.append(self.slr.action_at(s, t))
            for nt in nts:
                g = self.slr.goto_at(s, nt)
                row.append("" if g == -1 else str(g))
            tag = "even" if s % 2 == 0 else "odd"
            tv.insert("", "end", values=row, tags=(tag,))

        tv.tag_configure("even", background=BG_MAIN)
        tv.tag_configure("odd",  background=TABLE_ALT)

    # ── string parsing ────────────────────────────────────────────────────────
    def _run_parse(self):
        raw = self.test_input.get().strip()
        if not raw:
            return
        if self.grammar is None or self.engine is None:
            return
        try:
            tokens = tokenise(raw, self.grammar)
            steps  = self.engine.parse(tokens)
            last   = steps[-1].action if steps else ""
            if last.startswith("ACCEPT"):
                self.result_lbl.config(text="  ✔  ACCEPTED", fg=SUCCESS)
            else:
                self.result_lbl.config(text="  ✘  REJECTED", fg=ERROR_COL)
        except TokenError:
            self.result_lbl.config(text="  ⚠  LEXER ERROR", fg=WARNING)
        except Exception as ex:
            self.result_lbl.config(text="  ⚠  ERROR", fg=WARNING)


# ─────────────────────────────────────────────────────────────────────────────
if __name__ == "__main__":
    MainGUI()
