# Blueprint: Deformation of Gabor systems

| Document | Files (`GaborDeformation/`) | Paper |
|---|---|---|
| A_sets_measures | `Sets`, `Measures` | 2.2, 2.3, 4 |
| B_timefrequency | `TimeFrequency/{Shift,SchwartzWindow,Feichtinger,Reproducing,Pairing,WeakStar}` | 2.4 |
| C_operators | `TimeFrequency/Operators`, `Geometry` | 2.5 |
| D_wilson | `Wilson/{Line,Space,Isomorphism}` | A.2 (quoted, proved here) |
| E_sjostrand_molecules | `Sjostrand`, `ClosedRange`, `Molecules` | 3, A.1, A.3 |
| F_characterizations | `Frames`, `Riesz` | 5, Theorem 1.3 |
| G_deformation | `Deformation` | 6 |
| H_density_main | `Density`, `Main` | 1, 7 |

`Defs` has the definitions; `Localization/*` is copied from MR4019089 (`Localization/VENDORED.md`).

Imports: `Defs → Localization → Sets → Measures → Deformation`; `Defs → Shift → SchwartzWindow → Feichtinger (← Measures) → Reproducing → Pairing → {WeakStar, Operators}`;
`Operators → {Geometry → Density, Wilson/Isomorphism (← Line → Space)}`; `{Sjostrand, Isomorphism} → Molecules`; `{Molecules, Geometry, ClosedRange, WeakStar} → {Frames, Riesz} → Main (← Deformation, Density)`.
