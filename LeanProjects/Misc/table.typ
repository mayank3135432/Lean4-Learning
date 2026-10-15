#set text(font: "Liberation Serif", size: 14pt)

#align(center)[
  #table(
    columns: (2.2fr, 1.4fr, 1.3fr),
    rows: 2.2em,
    align: center + horizon,
    stroke: 0.8pt + black,
    inset: 8pt,

    // Header rows
    table.cell(rowspan: 2)[*Days*],
    table.cell(colspan: 2)[*Available Slots*],
    [*From*], [*To*],

    // Body rows
    [Monday],    [], [],
    [Tuesday],   [], [],
    [Wednesday], [], [],
    [Thursday],  [], [],
    [Friday],    [], [],
    [Saturday],  [], [],

    // Thick outer border
    table.hline(y: 0, stroke: 3pt),
    table.hline(y: 8, stroke: 3pt),
    table.vline(x: 0, stroke: 3pt),
    table.vline(x: 3, stroke: 3pt),
  )
]