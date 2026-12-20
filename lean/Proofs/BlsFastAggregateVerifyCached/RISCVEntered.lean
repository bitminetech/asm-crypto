import Proofs.BlsFastAggregateVerifyCached.RISCVArguments

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


open Crypto.Baseline (Address)
structure Entered (site : CallSite) (base : Address) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 site.delta
  link : t.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  fourth : t.reg 13#5 = site.fourth s
  fifth : t.reg 14#5 = site.fifth s
  r3 : t.reg 3#5 = s.reg 3#5
  r4 : t.reg 4#5 = s.reg 4#5
  r9 : t.reg 9#5 = s.reg 9#5
  r18 : t.reg 18#5 = s.reg 18#5
  r19 : t.reg 19#5 = s.reg 19#5
  r20 : t.reg 20#5 = s.reg 20#5
  r21 : t.reg 21#5 = s.reg 21#5
  r22 : t.reg 22#5 = s.reg 22#5
  r23 : t.reg 23#5 = s.reg 23#5
  r24 : t.reg 24#5 = s.reg 24#5
  r25 : t.reg 25#5 = s.reg 25#5
  r26 : t.reg 26#5 = s.reg 26#5
  r27 : t.reg 27#5 = s.reg 27#5

theorem entered_effect (site : CallSite) (base : Address) (s : CPU) :
    Entered site base s (entered site base s) := by
  have h := arguments_effect site s
  unfold entered
  generalize execute site.arguments s = u at h ⊢
  cases h
  constructor <;> simp_all (config := {decide := true}) [CPU.reg,CPU.put]

#print axioms entered_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64
