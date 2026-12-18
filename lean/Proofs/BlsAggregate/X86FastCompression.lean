import Proofs.BlsAggregate.X86Space
import Proofs.BlsG2Uncompress.ARMLocalMemory
import Proofs.BlsG2Uncompress.X86ParserProfile

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)


open Crypto.BlsG2Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsG2Uncompress.X86_64 (native_limbs)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)

namespace Fast
open Crypto.BlsG2Compress.X86_64.ADX (AffineConstants exponentArea oneArea modulusArea signConstantArea
  inverseAddArea inverseNegateArea multiplyPool squarePool constantsMember imageMember
  imageRegion Invocation Callee Caller input frame incoming stack clip)

def shared (base x : Val) := ∃ u, imageMember base u x ∨ constantsMember base u x

structure CompressionImage (base : Val) (o : Cpu) (a : Authority) : Prop where
  code : ∀ s, ∀ j : BlsG2Compress.X86_64.ADX.Image, loaded j.bytes (j.address base s) o
  valid : ∀ s j, (imageRegion base s j).Valid
  executeCode : ∀ s, ∀ j : BlsG2Compress.X86_64.ADX.Image, ∀ i < byteLength j.bytes,
    canonical (j.address base s + BitVec.ofNat 64 i) = true ∧ a.executable (j.address base s + BitVec.ofNat 64 i)
  apart : ∀ x, (layoutAt o).area.Contains x ∨ (output o).Contains x → ¬shared base x
  read : ∀ s x, constantsMember base s x → canonical x = true ∧ a.readable x
  children : ∀ child : Callee, canonical (child.base base) = true
  constants : AffineConstants base o

theorem affine_transport {base : Val} {o s : Cpu} (c : AffineConstants base o)
    (stable : ∀ x, constantsMember base o x → (byteView s.mem).cells x = (byteView o.mem).cells x) :
    AffineConstants base s := by
  have limbs (r : Region) (v : r.Valid) (size : 48 ≤ r.bytes)
      (inc : ∀ x, r.Contains x → constantsMember base o x) :
      readLimbs s.mem r.base = readLimbs o.mem r.base := by
    rw [native_limbs,native_limbs]
    exact words_of_same_cells _ v size (fun x h => stable x (inc x h))
  have inverse (r : Region) (v : r.Valid) (size : 48 + 8 ≤ r.bytes)
      (inc : ∀ x, r.Contains x → constantsMember base o x) :
      s.mem.readSize .q (r.base + 48#64) = o.mem.readSize .q (r.base + 48#64) :=
    read_word_of_frame v (fun x h => stable x (inc x h)) 48 size
  have exp (x) (h : (exponentArea base).Contains x) : constantsMember base o x := .inl (.inl (.inl h))
  have unit (x) (h : (oneArea base).Contains x) : constantsMember base o x := .inl (.inl (.inr (.inl h)))
  have modp (x) (h : (modulusArea base).Contains x) : constantsMember base o x := .inl (.inl (.inr (.inr (.inl h))))
  have mul (op x) (h : (multiplyPool base o op).Contains x) : constantsMember base o x :=
    .inl (.inr (.inl ⟨op,h⟩))
  have sq (op x) (h : (squarePool base o op).Contains x) : constantsMember base o x :=
    .inl (.inr (.inr ⟨op,h⟩))
  refine ⟨c.signValid,c.signAligned,?_,c.exponentValid,c.exponentAligned,c.oneValid,c.modulusValid,c.modulusAligned,
    ?_,?_,?_,?_,c.inverseAddValid,c.inverseNegateValid,?_,?_,c.multiplyValid,?_,?_,c.squareValid,?_,?_⟩
  · exact (limbs _ c.signValid (by exact of_decide_eq_true rfl) (fun _ h => .inr (.inr (.inl h)))).trans c.signModulus
  · rw [limbs _ c.exponentValid (by exact of_decide_eq_true rfl) exp];exact c.exponentValue
  · rw [limbs _ c.oneValid (by exact of_decide_eq_true rfl) unit];exact c.oneValue
  · exact (limbs _ c.modulusValid (by exact of_decide_eq_true rfl) modp).trans c.modulusValue
  · exact (inverse _ c.modulusValid (by exact of_decide_eq_true rfl) modp).trans c.inverseValue
  · exact (limbs _ c.inverseAddValid (by exact of_decide_eq_true rfl)
      (fun _ h => .inl (.inl (.inr (.inr (.inr (.inl h))))))).trans c.inverseAddValue
  · exact (limbs _ c.inverseNegateValid (by exact of_decide_eq_true rfl)
      (fun _ h => .inl (.inl (.inr (.inr (.inr (.inr h))))))).trans c.inverseNegateValue
  · intro op
    exact (limbs _ (c.multiplyValid op) (by cases op <;> exact of_decide_eq_true rfl) (mul op)).trans (c.multiplyModulus op)
  · exact (inverse _ (c.multiplyValid .multiply) (by exact of_decide_eq_true rfl) (mul .multiply)).trans c.multiplyInverse
  · intro op
    exact (limbs _ (c.squareValid op) (by cases op <;> exact of_decide_eq_true rfl) (sq op)).trans (c.squareModulus op)
  · exact (inverse _ (c.squareValid .multiply) (by exact of_decide_eq_true rfl) (sq .multiply)).trans c.squareInverse

theorem encoding {o s : Cpu} {p : G2} {a : Authority} (v : Access o a)
    (img : CompressionImage (Child.compress.receiver o.rip) o a) (r : Encoding o p s) :
    ∃ c : Invocation (Child.compress.receiver o.rip), c.cpu = s ∧ Subset c.authority a := by
  let base := Child.compress.receiver o.rip
  let f := layoutAt o
  let b := side (header o).count
  have g := v.placed.good
  have src : input s = f.buffer b := by rw [input,r.source,Stack.buffer_eq]
  have dst : BlsG2Compress.X86_64.ADX.output s = output o := by rw [BlsG2Compress.X86_64.ADX.output,r.dest];rfl
  have link : incoming s = childLink o := by rw [incoming,stack,r.stack];rfl
  have srcIn x (h : (input s).Contains x) := v.inside _ (g.buffer_inside b x (src ▸ h))
  have child x (hit : (frame s).Contains x) : f.callee.Contains x := by
    rw [frame,stack,r.stack] at hit
    exact g.pushStack 1784 (by change 1784+8 ≤ 2464;decide) _ hit
  have owned x (hit : (BlsG2Compress.X86_64.ADX.scope base s).exclusive x) : f.area.Contains x ∨ (output o).Contains x :=
    hit.elim (fun h => .inr (dst ▸ h)) (fun h => .inl (g.child_inside x (child x h)))
  have stable x (h : shared base x) := v.unchanged r.acc.stable x (fun k => img.apart x (.inl k) h)
  have call : ∃ c : Caller base, c.cpu = s ∧ c.authority = a := by
    refine ⟨{
      cpu := s, authority := a, atEntry := r.entry, live := r.live
      stackAlign := by rw [stack,r.stack];exact v.stack.2
      alignedInput := by rw [input,r.source];exact v.buffer _
      alignedOutput := by rw [dst];exact v.placed.outputAligned
      stackAvailable := by rw [stack,r.stack];exact Nat.le_trans (by decide : 1784 ≤ 2456) v.stack.1
      validInput := by rw [src];exact g.buffer_valid _
      validOutput := by rw [dst];exact v.placed.dest
      validReturn := by rw [link];exact v.linkValidChild
      validCode := img.valid s
      inputOutput := fun x h => v.placed.outStack x ⟨dst ▸ h.2,srcIn _ h.1⟩
      stackInput := fun x h => v.apart x ⟨child x h.1,g.buffer_inside b x (src ▸ h.2)⟩
      stackOutput := fun x h => v.placed.outStack x ⟨dst ▸ h.2,g.child_inside x (child _ h.1)⟩
      returnOutput := fun x h => v.placed.outStack x ⟨dst ▸ h.2,g.child_inside x (v.linkInside x (link ▸ h.1))⟩
      noCodeWrite := fun x h hit => img.apart x (owned x h) ⟨s,.inl hit⟩
      noConstantWrite := fun x h hit => img.apart x (owned x h) ⟨s,.inr hit⟩
      loaded := ?_, executeCode := img.executeCode s
      returnCanonical := by rw [stack,r.link];exact (v.auth.code 419 (by decide +kernel)).1
      childCanonical := img.children
      readInput := fun x h => v.stackRead x (srcIn x h)
      readOutput := by rw [dst];exact v.outputRead
      writeOutput := by rw [dst];exact v.outputWrite
      readFrame := fun x h => v.stackRead x (g.child_inside x (child _ h))
      writeFrame := fun x h => v.stackWrite x (g.child_inside x (child _ h))
      readReturn := fun x h => v.stackRead x (g.child_inside x (v.linkInside x (link ▸ h)))
      readConstants := img.read s
      canonical := ?_
      affineConstants := affine_transport img.constants (fun x h => by
        simp only [byteView,Arm64.Memory.ofFn,stable x ⟨o,.inr h⟩])
    },rfl,rfl⟩
    · intro j n fit
      have eq := stable _ ⟨s,.inl ⟨j,caller_region_contains_offset _ (img.valid s j) n fit⟩⟩
      change UInt8.ofBitVec (s.mem.read ((imageRegion base s j).base + BitVec.ofNat 64 n)) = _
      rw [eq];exact img.code s j n fit
    · change Crypto.BlsG2Neg.Valid (BlsG2Compress.X86_64.point s)
      rw [compressedPoint,r.source];exact exact_point r.acc.value
  obtain ⟨c,eq,rights⟩ := call
  refine ⟨clip c,eq,?_⟩
  rw [← rights]
  exact ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩

end Fast

#print axioms Fast.affine_transport
#print axioms Fast.encoding

end Crypto.BlsAggregate.X86_64
