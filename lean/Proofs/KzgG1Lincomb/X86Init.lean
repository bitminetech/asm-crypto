import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Latch
import Proofs.KzgG1Lincomb.X86Enter
import Proofs.KzgG1Lincomb.X86Read


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z

omit z in
theorem compose {V : States} {i : Nat} {x : Bool → Point}
    (pre : w.Stable S T) (act : a.model.Write T U i x) (post : w.Stable U V) (hi : i < 258) :
    a.model.Write S V i x :=
  ⟨fun b => post _ hi b _ (act.1 b),fun j hj ne b v g =>
    post _ hj b _ (act.2 j hj ne b v (pre _ hj b v g))⟩

omit z in
theorem empty (s : Cpu) : Converted w.req w.vector (view s) 0 :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem init (h : ∀ b, w.At b (S b) .start) :
    a.model.Move S (if w.req.n = 0 then .done else .convert 0) 0 (fun _ => G1.zero) := by
  obtain ⟨T,p,t⟩ := a.doInitStart z (S := S) (fun b => (h b).toHere)
  let job : Job w := ⟨.init,77,w.constant,w.req.place 0,z.fixed.valid,rfl,z.aligned,
    w.layout.place (by decide),z.apart (by decide),(fragments w.adx).initWordOK,(by decide)⟩
  have beg (b : Bool) : w.Begin job b (T b) := by
    refine ⟨(t b).toHere,?_,(t b).result,(t b).zero,(t b).access z⟩
    change (T b).regs.get .r11 = w.constant.base
    rw [(t b).literal,(h b).pc,BitVec.add_assoc]
    rfl
  obtain ⟨U,r,u⟩ := a.transfer z job beg (w.layout.place_stack (by decide))
  have written : a.model.Write S U 0 (fun _ => G1.zero) := by
    apply a.compose (T := T) (U := U) (Quiet.stable (fun b => (t b).toQuiet)) _ (fun _ _ _ _ v => v) (by decide)
    exact Family.written (by decide) _ (fun b => (t b).toCore.zero z) (fun b => (u b).copied)
  have scalars (b : Bool) : factorBase (U b) = w.req.scalars :=
    (u b).scalars.trans ((t b).newValue.trans (h b).mark)
  split
  · rename_i hn
    obtain ⟨V,q,v⟩ := a.doInitGuard z (off := 625) (S := U)
      (fun b => (u b).toHere) (by
        intro b;rw [(u b).count,hn,if_pos (by rfl),BitVec.add_assoc];rfl)
    exact ⟨V,((p.join r).join q).route (by omega),fun b => ⟨(v b).toHere,trivial,empty _⟩,
      a.compose (fun _ _ _ _ g => g) written (Quiet.stable (fun b => (v b).toQuiet)) (by decide)⟩
  · rename_i hn
    obtain ⟨V,q,v⟩ := a.doInitGuard z (off := 107) (S := U)
      (fun b => (u b).toHere) (by
        intro b;rw [(u b).count,if_neg (mt (word_zero (SessionLimit w)).mp hn),BitVec.add_assoc];rfl)
    obtain ⟨W,m,g⟩ := a.doConvertStart z (S := V) (fun b => (v b).toHere)
    refine ⟨W,(((p.join r).join q).join m).route (by omega),?_,
      a.compose (fun _ _ _ _ g => g) written ((Quiet.stable (fun b => (v b).toQuiet)).trans
        (Quiet.stable (fun b => (g b).toQuiet))) (by decide)⟩
    intro b
    exact ⟨(g b).toHere,⟨(g b).cursor,(g b).sameBase.trans ((v b).sameBase.trans (scalars b))⟩,empty _⟩

#print axioms init

end Family
end Session
end Crypto.Kzg.G1Lincomb.X86_64
