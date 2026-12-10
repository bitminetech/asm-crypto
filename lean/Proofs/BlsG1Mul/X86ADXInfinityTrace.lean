import Proofs.BlsG1Mul.X86ADXInfinityReplay
import Proofs.BlsG1Mul.X86InfinityTrace

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)
open Crypto.X86_64 (Event)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

def roundInfinityTrace (s : Cpu) : List Event :=
  let a := execute (onePhase false) s
  let b := execute (onePhase true) a
  (parentTrace (onePhase false) s ++ parentTrace (onePhase true) a) ++ parentTrace zeroPrep b

private theorem parent_trace_agrees (ops : List Instr) (s : Cpu) :
    parentTrace ops s = Crypto.BlsG1Mul.Standard.X86_64.parentTrace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    unfold parentTrace Crypto.BlsG1Mul.Standard.X86_64.parentTrace
    rw [ih]

private theorem trace_agrees (s : Cpu) :
    roundInfinityTrace s = Crypto.BlsG1Mul.Standard.X86_64.roundInfinityTrace s := by
  simp only [roundInfinityTrace,Crypto.BlsG1Mul.Standard.X86_64.roundInfinityTrace,parent_trace_agrees]
  rfl

theorem round_infinity_public {base : Val} {authS authT : Authority} {s t : Cpu}
    (pcS : s.rip = base + 213#64) (pcT : t.rip = base + 213#64)
    (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    (loS : (pointRegion (s.regs.get .rsp+144#64)).Valid)
    (hiS : (pointRegion (s.regs.get .rsp+192#64)).Valid)
    (loApartS : (pointRegion (s.regs.get .rsp+144#64)).Disjoint ⟨oneLiteral base,48⟩)
    (hiApartS : (pointRegion (s.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩)
    (writeS : ∀ i : Fin 18, WriteWord authS (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (writeT : ∀ i : Fin 18, WriteWord authT (t.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    roundInfinityTrace s = roundInfinityTrace t := by
  rw [trace_agrees,trace_agrees]
  exact Crypto.BlsG1Mul.Standard.X86_64.round_infinity_public pcS pcT ls lt sp pool loS hiS loApartS hiApartS writeS writeT

#print axioms round_infinity_public
end Crypto.BlsG1Mul.Standard.X86_64.ADX
