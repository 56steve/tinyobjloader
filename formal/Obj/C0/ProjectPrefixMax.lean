import Obj.C0.ProjectPrefix
import Obj.C0.CoordMaxLoop
import Obj.C0.Newell

set_option linter.unusedSimpArgs false

namespace Obj.C0

open Obj.C0.Gen

def ppmNewellInitList : List Instr :=
  [.const 3 (.int IntTy.u32 0),
   .const 4 (.f64 0),
   .const 5 (.f64 0),
   .const 6 (.f64 0),
   .jump 4]

def ppmNewellTestList : List Instr :=
  [.bin 7 .lt (some IntTy.u32) 3 1, .branch 7 5 6]

def ppmNewellTail : List Instr :=
  [.const 45 (.int IntTy.u32 1),
   .bin 3 .add (some IntTy.u32) 3 45,
   .jump 4]

def ppmNewellBody : List Instr :=
  newellIndexBody ++ newellLoadA ++ newellLoadB ++ newellArith ++ ppmNewellTail

def projectPrefixMax : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    #[
      .field 46 0 0,
      .load 47 (.f32) 46,
      .fcast 48 .f64 47,
      .field 49 0 4,
      .load 50 (.f32) 49,
      .fcast 51 .f64 50,
      .field 52 0 8,
      .load 53 (.f32) 52,
      .fcast 54 .f64 53,
      .const 55 (.f64 0),
      .call (some 56) 12 #[0, 1],
      .jump 1
    ],
    #[
      .const 17 (.int IntTy.u32 4),
      .bin 18 .band (some IntTy.u32) 2 17,
      .branch 18 2 3
    ],
    #[
      .field 19 3 0,
      .load 4 .f32 19,
      .fcast 4 .f64 4,
      .field 19 3 4,
      .load 5 .f32 19,
      .fcast 5 .f64 5,
      .field 19 3 8,
      .load 6 .f32 19,
      .fcast 6 .f64 6,
      .jump 6
    ],
    ppmNewellInitList.toArray,
    ppmNewellTestList.toArray,
    ppmNewellBody.toArray,
    #[
      .ret none
    ]
  ]

end Obj.C0