import Proofs.KzgVerifyImpl.X86Publish

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG1Uncompress.X86_64 (wrapper_observations_length)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure PadRights (l : Layout) (auth : Authority) : Prop where
  write : ∀ second, ∀ i < 6, ∀ j < 8,
    canonical (l.pairs + padOffset second + BitVec.ofNat 64 (8 * i + j)) = true ∧
    auth.writable (l.pairs + padOffset second + BitVec.ofNat 64 (8 * i + j))

def padded (second : Bool) (s : Cpu) := execute (padCode second) s
def afterPad (second : Bool) : Nat := if second then 1601 else 814

structure Filled (l : Layout) (base : Val) (a s t : Cpu) (second : Bool) : Prop where
  regs : Active l (stack a) t
  pc : t.rip = base + BitVec.ofNat 64 (afterPad second)
  mem : memory t = writeWords (memory s) (l.pairs + padOffset second) (fun _ => 0) 6


theorem Progress.fill {second : Bool} (h : Progress l base a s (padPC second)) :
    Filled l base a s (padded second s) second := by
  obtain ⟨m,live,pc,keep⟩ := pad_effect second s h.regs.live
  refine ⟨?_,?_,?_⟩
  · refine ⟨(keep .rsp (by decide) (by decide)).trans h.regs.stack,
      (keep .rbx (by decide) (by decide)).trans h.regs.setup,
      (keep .rbp (by decide) (by decide)).trans h.regs.area,
      (keep .r12 (by decide) (by decide)).trans h.regs.output,
      (keep .r13 (by decide) (by decide)).trans h.regs.pairs,
      live⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]
    cases second <;> rfl
  · rw [h.regs.pairs] at m
    exact m

theorem fill_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (g : PadRights l auth) (second : Bool)
    (h : Progress l base a s (padPC second)) (j : Progress l base b t (padPC second))
    (_same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 14 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (padded second s) ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (padded second t) := by
  have i := h.effect p
  have w := j.effect q
  have left := pad_linked second s h.pc h.regs.live (p.image _ i) p.code (by rw [h.regs.pairs];exact g.write second)
  have right := pad_linked second t j.pc j.regs.live (q.image _ w) q.code (by rw [j.regs.pairs];exact g.write second)
  rw [pad_same second s t h.regs.live j.regs.live (h.pc.trans j.pc.symm) (h.regs.pairs.trans j.regs.pairs.symm)] at left
  exact ⟨_,by rw [wrapper_observations_length];exact Nat.le_refl 14,left,right⟩

#print axioms Progress.fill
#print axioms fill_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
