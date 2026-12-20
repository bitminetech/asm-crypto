import Proofs.BlsFastAggregateVerifyCached.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def CallSite.first : CallSite → CPU → Addr
  | .validate, s => s.reg 25#5
  | .add, s => s.reg 2#5
  | .core, s => s.reg 2#5

def CallSite.second : CallSite → CPU → Addr
  | .validate, s => s.reg 2#5 + 144#64
  | .add, s => s.reg 26#5 + 56#64
  | .core, s => s.reg 20#5

def CallSite.third : CallSite → CPU → Addr
  | .validate, s => s.reg 12#5
  | .add, s => s.reg 2#5 + 144#64
  | .core, s => s.reg 21#5

def CallSite.fourth : CallSite → CPU → Addr
  | .validate, s => s.reg 13#5
  | .add, s => s.reg 13#5
  | .core, s => s.reg 22#5

def CallSite.fifth : CallSite → CPU → Addr
  | .validate, s => s.reg 14#5
  | .add, s => s.reg 14#5
  | .core, s => s.reg 23#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)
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

theorem arguments_effect (site : CallSite) (s : CPU) :
    Prepared site s (execute site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.first,CallSite.second,CallSite.third,CallSite.fourth,CallSite.fifth,
    CallSite.start,CallSite.offset,CallSite.arguments,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,
      CPU.reg,BitVec.add_assoc]

#print axioms arguments_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64
