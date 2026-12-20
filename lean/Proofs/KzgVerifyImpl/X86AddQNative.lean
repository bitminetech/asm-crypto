import Proofs.BlsHashToG2Point.X86AddRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Addition

open Crypto.BlsG2Add.X86_64
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.Baseline

open X86
open Crypto.X86_64 (Event byteView platformState)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

variable {base : BitVec 64}

structure Run (h : Resources base) (log : List Event) (t : Cpu) : Prop where
  path : Path h.cpu h.authority h.cpu log t
  route : CallRoute (clip h) t log
  val : CallResult (clip h) t
  result : pointValue (byteView t.mem) (h.cpu.regs.get .rdx) =
    BlsG2Add.reference (readPoint (byteView h.cpu.mem) (h.cpu.regs.get .rdi)) (readPoint (byteView h.cpu.mem) (h.cpu.regs.get .rsi))

theorem run (h : Resources base) : ∃ t e, Run h e t := by
  obtain ⟨t,e,path,route,val⟩ := native_call (clip h)
  refine ⟨t,e,Path.weaken (clip_subset h) path,route,val,?_⟩
  have eq : pointValue (byteView t.mem) (h.cpu.regs.get .rdx) =
    BlsG2Add.reference (readPoint (byteView h.cpu.mem) (h.cpu.regs.get .rdi))
      (readPoint (byteView h.cpu.mem) (h.cpu.regs.get .rsi)) := val.value
  exact eq


theorem Run.length {a : Resources base} {t : Cpu} {e}
    (p : Run a e t) : e.length = traceBound := by
  exact route_count p.route

theorem Run.public {a b : Resources base} {s t : Cpu} {e f}
    (p : Run a e s) (q : Run b f t) (same : SamePublic a.cpu b.cpu) : e = f := by
  exact call_public (clip a) (clip b) same p.route q.route

#print axioms run
#print axioms Run.length
#print axioms Run.public

end Crypto.Kzg.VerifyImpl.X86_64.Addition
