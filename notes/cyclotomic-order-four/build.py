#!/usr/bin/env python3
"""Assemble cyclotomic-order-four.tex from the three topic notes and the new_*.tex files.
Run from this folder: python3 build.py && pdflatex cyclotomic-order-four (twice)."""
import re
src = {'T': '../ternary-two-thirds/ternary-two-thirds.tex',
       'Q': '../quaternary-heights/quaternary-heights.tex',
       'B': '../cyclotomic-bounds/cyclotomic-bounds.tex'}
lines = {k: open(v).read().split('\n') for k, v in src.items()}
keymap = {'T': {'Bz': 'Bz10', 'K': 'K07'}, 'Q': {}, 'B': {}}

def chunk(k, a, b, demote=0, patches=()):
    s = '\n'.join(lines[k][a-1:b])
    s = re.sub(r'\\(label|ref|eqref)\{([^}]*)\}', lambda m: '\\%s{%s:%s}' % (m.group(1), k, m.group(2)), s)
    def cite(m):
        keys = [keymap[k].get(x.strip(), x.strip()) for x in m.group(2).split(',')]
        return '\\cite%s{%s}' % (m.group(1) or '', ','.join(keys))
    s = re.sub(r'\\cite(\[[^\]]*\])?\{([^}]*)\}', cite, s)
    for _ in range(demote):
        s = s.replace('\\subsection', '\\subsubsection').replace('\\section', '\\subsection')
    for old, new in patches:
        assert old in s, old
        s = s.replace(old, new)
    return s + '\n'

def bib():
    items = {}
    for k in 'TQB':
        t = '\n'.join(lines[k])
        t = t[t.index('\\begin{thebibliography}'):t.index('\\end{thebibliography}')]
        for part in t.split('\\bibitem')[1:]:
            key, rest = re.match(r'\{([^}]*)\}(.*)', part, re.S).groups()
            key = keymap[k].get(key, key)
            items.setdefault(key, rest.strip())
    out = ['\\begin{thebibliography}{99}']
    for key in sorted(items, key=str.lower):
        out.append('\\bibitem{%s} %s' % (key, items[key]))
    out.append('\\end{thebibliography}')
    return '\n'.join(out) + '\n'

pre = r'''\documentclass[11pt]{article}
\usepackage[margin=1.1in]{geometry}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage{amssymb,amsmath,amsthm}
\usepackage[hidelinks]{hyperref}
\usepackage{xcolor}
\usepackage{booktabs}
\usepackage{listings}

\lstset{basicstyle=\ttfamily\small,columns=fullflexible,keepspaces=true,
  literate={∀}{{$\forall$}}1 {∧}{{$\land$}}1 {≤}{{$\le$}}1 {ℤ}{{$\mathbb{Z}$}}1 {ℕ}{{$\mathbb{N}$}}1 {→}{{$\to$}}1}

\newtheorem{theorem}{Theorem}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{conjecture}[theorem]{Conjecture}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{question}[theorem]{Question}

\newcommand{\Lean}{\textsc{Lean}}
\emergencystretch=3em

\title{Cyclotomic polynomials of order at most four:\\ coefficient bounds and their Lean proofs}
\author{Joris Esch \and Claude (Anthropic) \and OpenAI}
\date{December 19, 2026}

\begin{document}
\maketitle

'''
new = lambda f: open(f).read() + '\n'
doc = [pre, new('new_front.tex'),
       chunk('T', 46, 153),
       new('new_summary.tex'),
       chunk('B', 225, 332, patches=[
           ('in the table of Section~3', 'for the height'),
           ('come from the\nheight bound of Section~4', 'come from the\nheight bound of Section~\\ref{sec:quaternary}'),
           ('(sources in the note \\emph{ternary-two-thirds})', '(sources in Appendix~\\ref{T:sec:values})'),
           ('note \\emph{quaternary-heights}', 'Appendix~\\ref{app:examples}'),
       ]),
       '\\section{Order three: a Lean proof of $A(pqr)\\le\\frac23p$}\\label{sec:ternary}\n\n',
       chunk('T', 154, 278, demote=1),
       '\\section{Order four: the best constant we can prove}\\label{sec:quaternary}\n\n',
       chunk('Q', 156, 220, demote=1),
       chunk('Q', 406, 581, demote=1),
       new('new_730.tex'),
       '\\appendix\n\n',
       chunk('T', 279, 472),
       '\\section{Order four: two examples, $M(3,5)=10$ and $M(3,7)=14$}\\label{app:examples}\n\n',
       chunk('Q', 221, 405, demote=1),
       chunk('Q', 641, 751),
       '\\section{Orders five and six, and general order}\\label{app:higher}\n\n',
       chunk('B', 38, 218, demote=1),
       chunk('B', 333, 369, demote=1),
       chunk('Q', 752, 802),
       bib(), '\\end{document}\n']
out = '\n'.join(doc)
# wording that referred to the three separate notes
final = [
    ('everything the rest of the note uses about cyclotomic polynomials. Nothing\nhere is new; it is collected so that the note can be read without other sources.',
     'everything the rest of the paper uses about cyclotomic polynomials. Nothing\nhere is new; it is collected so that the paper can be read without other sources. A longer\nelementary introduction is Brookfield~\\cite{Brookfield}.'),
    ('this note is about its formal verification', 'this section is about its formal verification'),
    ('Section~\\ref{Q:sec:primer}', 'Section~\\ref{T:sec:primer}'),
    ('and formally in the note\n\\emph{ternary-two-thirds} of this repository)', 'and formally in Section~\\ref{sec:ternary})'),
    ('Section~\\ref{Q:sec:seventhirty}', 'Section~\\ref{sec:seventhirty}'),
    ('gives the table in Section~1.', 'gives the table in Section~\\ref{Q:sec:examples}.'),
    ('see Theorem~1 of \\emph{quaternary-heights}:', 'see the proof of Theorem~\\ref{Q:thm:general}:'),
    ('are in \\emph{quaternary-heights}.', 'are in Section~\\ref{Q:sec:third}.'),
    ('note \\emph{ternary-two-thirds})', 'Section~\\ref{sec:ternary})'),
    ('\\texttt{quaternary\\_bound\\_half}; note \\emph{quaternary-heights})', '\\texttt{quaternary\\_bound\\_half}; Section~\\ref{Q:sec:half})'),
    ('\\texttt{quaternary\\_bound\\_quarter}; note \\emph{quaternary-heights})', '\\texttt{quaternary\\_bound\\_quarter}; Section~\\ref{Q:sec:quarter})'),
    ('see\n\\emph{quaternary-heights}, the remark after the constant $\\frac12$.', 'see\nthe remark at the end of Section~\\ref{Q:sec:half}.'),
    ('\\le2p\\bigl((ab-1)p+p-\\mu\\bigr),\n  \\qquad\\mu=\\min(b,p-b)=\\|q^{-1}\\|.\n\\]\nWith',
     '\\le2p\\bigl((ab-1)p+p-\\mu\\bigr),\n\\]\nwhere $\\mu=\\min(b,p-b)=\\|q^{-1}\\|$. With'),
    ('\\psi\\bigl((n-si)\\bmod m\\bigr),\\qquad\n  \\psi=f(x)\\,g(x^r)=', '\\psi\\bigl((n-si)\\bmod m\\bigr),\n\\]\n\\[\n  \\psi=f(x)\\,g(x^r)='),
    ("The research draft of the OpenAI model", "The OpenAI model's research draft"),
    ('and Section~\\ref{Q:sec:quarter} to $\\frac14$.', 'Section~\\ref{Q:sec:quarter} to $\\frac14$, and Section~\\ref{sec:seventhirty} to $\\frac7{30}$.'),
    ('$[\\frac2{27},\\frac14]$ (with Section~\\ref{Q:sec:quarter})', '$[\\frac2{27},\\frac7{30}]$ (with Section~\\ref{sec:seventhirty})'),
    ('$0.0055$ and $\\frac14$ (the latter from Theorem~\\ref{Q:thm:quarter})', '$0.0055$ and $\\frac7{30}$ (the latter from Theorem~\\ref{thm:seventhirty})'),
    ('run by \\texttt{native\\_decide}; note \\emph{quaternary-heights})', 'run by \\texttt{native\\_decide}; Section~\\ref{sec:seventhirty})'),
]
for old, new in final:
    assert old in out, old
    out = out.replace(old, new)
open('cyclotomic-order-four.tex', 'w').write(out)
