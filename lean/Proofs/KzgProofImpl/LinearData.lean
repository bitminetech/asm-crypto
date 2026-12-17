import Proofs.KzgProofImpl.Agreement
import Proofs.BlsFp12Mul.ARMBorrowView
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch slot residue words words_same)
open Crypto.Kzg.QuotientInDomain (Holds)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f g : Stack} {m n k u : Arm64.Memory} {p : Address} {i : Nat}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

variable {st st' : TrustedSetup} {r' : Request} {m' : Arm64.Memory}

theorem ReadyLinear.at_call (l : Layout r f) (h : ReadyLinear r st m n)
    (stable : BatchInverse.Outside f.callee (mark r n) k) :
    ReadyLinear r st m k := by
  have keep : ReturnFrame r f n k (fun q => r.length.Contains q ∨ r.arena.Contains q) :=
    ⟨fun q hf hd => (stable q hf).trans ((mark_frame (f := f) l.valid n).outside q hf hd)⟩
  have sub : ∀ q, r.length.Contains q ∨ r.arena.Contains q → r.scratch.Contains q :=
    fun q x => x.elim (l.valid.length_inside q) (l.valid.arena_inside q)
  have val : Holds r.value n k := fun p hp =>
    keep.outside p (mt (l.child p) (l.apart p (.inr (.inr (.inr hp)))))
      (fun x => l.valid.scratchValue p ⟨sub p x,hp⟩)
  have coeff : Holds r.quotient n k := fun p hp =>
    keep.outside p (mt (l.child p) (l.apart p (.inr (.inl (l.valid.quotient_inside p hp)))))
      (fun x => x.elim (fun a => l.valid.quotient_length p ⟨hp,a⟩) (fun a => l.valid.quotient_arena p ⟨hp,a⟩))
  exact h.move l.valid ⟨keep.shared l (fun q a => .inl (sub q a)),val⟩ coeff

theorem Request.Result.keep (a : r.Result st m n) (ok : r.Valid)
    (h : ∀ p, r.writable p → k.cells p = n.cells p) : r.Result st m k := by
  have val : Holds r.value n k := fun p hp => h p (.inr (.inr hp))
  obtain ⟨p,x,y,z⟩ := a.output
  exact ⟨(val.residue_eq ok.value rfl).trans a.value,p,
    x.move (G1Fft.same_point ok.out rfl (fun p hp => h p (.inr (.inl hp)))),y,z⟩

theorem ReturnFrame.value (a : ReturnFrame r f n k r.combination.writable) (l : Layout r f) :
    Holds r.value n k :=
  fun p hp => a.outside p (mt (l.child p) (l.apart p (.inr (.inr (.inr hp)))))
    (fun w => w.elim (fun x => l.valid.scratchValue p ⟨l.valid.arena_inside p x,hp⟩)
      (fun x => l.valid.apart p ⟨x,hp⟩))

def linearScope (r : Request) (f : Stack) : BorrowScope where
  shared p := ¬(f.callee.Contains p ∨ r.combination.writable p)
  exclusive p := f.callee.Contains p ∨ r.combination.writable p

theorem linear_held (r : Request) (f : Stack) (p : Address) : (linearScope r f).protected p :=
  (Classical.em _).symm

structure LinearData (r : Request) (st : TrustedSetup) (m n : Arm64.Memory) : Prop where
  setup : r.Setup st n
  inputs : r.combination.Inputs n
  exact : (r.combination.xs n).toArray = (r.scalars m).toArray

theorem LinearData.limit (a : LinearData r st m n) (b : BorrowScope) :
    LinearData r st m (restrictMem b n) := by
  have setup : r.Setup st (restrictMem b n) := by
    constructor
    · simpa only [G1Fft.Canonical,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
        restricted_read64] using a.setup.data
    · simpa only [G1Fft.Curve,G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
        restricted_read64] using a.setup.curve
    · simpa only [G1Lincomb.Request.src,G1Fft.cells,Crypto.BlsG1Double.readPoint,
        Crypto.BlsFpNeg.ARM64.readWords,restricted_read64] using a.setup.value
  refine ⟨setup,⟨?_,?_,setup.data,setup.curve,?_⟩,?_⟩
  · rw [restricted_read64];exact a.inputs.count
  · rw [restricted_read64];exact a.inputs.size
  · simpa only [Fft.Canonical,Fft.cells,residue,readLimbs,restricted_read64] using a.inputs.scalars
  · simpa only [G1Lincomb.Request.xs,Fft.values,Fft.cells,residue,readLimbs,restricted_read64] using a.exact

theorem Request.Result.restore (b : BorrowScope) (a : r.Result st m (restrictMem b n)) :
    r.Result st m n := by
  obtain ⟨p,x,y,z⟩ := a.output
  refine ⟨?_,p,x.move ?_,y,z⟩
  · simpa only [residue,readLimbs,restricted_read64] using a.value
  · simp only [Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]

theorem LinearData.scalars (a : LinearData r st m n) (b : LinearData r' st' m' k)
    (req : r = r') (z : r.eval.atZ m = r'.eval.atZ m')
    (poly : r.eval.polynomial m = r'.eval.polynomial m') :
    r.combination.xs n = r.combination.xs k := by
  subst r'
  have same : r.scalars m = r.scalars m' := by
    simp only [Request.scalars,Evaluate.Request.answer,z,poly]
  apply Vector.toArray_inj.mp
  exact a.exact.trans ((congrArg List.toArray same).trans b.exact.symm)

theorem LinearData.finish {code : BitVec 64} (a : LinearData r st m n)
    (val : residue k r.y = encodeValue (r.eval.answer m)) (run : r.combination.Result n k code) :
    r.Result st m k :=
  Request.finish a.setup a.exact val run

#print axioms LinearData.limit
#print axioms LinearData.scalars
end Crypto.Kzg.ProofImpl
