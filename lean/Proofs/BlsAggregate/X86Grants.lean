import Proofs.BlsAggregate.X86Space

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


open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {o t : Cpu} {a : Authority}

theorem Access.savedInside (v : Access o a) (p : Val) (h : (entrySaved o).Contains p) :
    (layoutAt o).area.Contains p := by
  have eq : (layoutAt o).savedArea = entrySaved o := by rw [v.placed.good.saved_eq];rfl
  rw [← eq] at h
  exact v.placed.good.inside _ _ (by change 3384-48+48 ≤ 3384;decide) p h

theorem Access.headerWord (v : Access o a) (i : Nat) (fit : i + 8 ≤ 24) :
    ReadWord a (listBase o + BitVec.ofNat 64 i) := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have lo := v.placed.input.afterHeader
  have hi := v.placed.input.fits
  exact v.inputRead _ (caller_region_contains_offset _ v.placed.input.valid (i+j)
    (by change i+j < (header o).size;omega))

theorem Access.returnReads (v : Access o a) :
    ∀ i < 56, canonical ((layoutAt o).low+872#64+BitVec.ofNat 64 i) = true ∧
      a.readable ((layoutAt o).low+872#64+BitVec.ofNat 64 i) := by
  intro i hi
  have anchor : (layoutAt o).low+872#64 = (entrySaved o).base := by
    change o.regs.get .rsp-920#64+872#64 = o.regs.get .rsp-48#64
    bv_omega
  rw [anchor]
  by_cases short : i < 48
  · exact v.stackRead _ (v.savedInside _ (caller_region_contains_offset _ (saved_valid v.placed) i short))
  · have pos : (entrySaved o).base + BitVec.ofNat 64 i =
        o.regs.get .rsp + BitVec.ofNat 64 (i-48) := by
      have eq : BitVec.ofNat 64 i = 48#64 + BitVec.ofNat 64 (i-48) := by
        rw [← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]
      change o.regs.get .rsp-48#64 + _ = _
      rw [eq,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [pos]
    exact v.linkRead _ (caller_region_contains_offset _ v.linkValid (i-48) (by change i-48 < 8;omega))

theorem Access.writes (v : Access o a) (off n : Nat) (fits : off + 8*n ≤ 864) :
    Writes a ((layoutAt o).low + BitVec.ofNat 64 off) n := by
  rintro i hi _ ⟨j,hj,rfl⟩
  change j < 8 at hj
  rw [BitVec.add_assoc (_ + BitVec.ofNat 64 off),← BitVec.ofNat_add]
  have window := v.placed.good.window off (8*n) fits
  exact v.stackWrite _ (v.inside _ (window.2 _ (caller_region_contains_offset _ window.1 (8 * i+j)
    (by change 8 * i+j < 8*n;omega))))

theorem Access.initRights (v : Access o a) : InitRights a o.rip (layoutAt o).low := by
  refine ⟨?_,?_,v.writes 48 6 (by decide),v.writes 96 6 (by decide),v.writes 144 18 (by decide)⟩
  · rintro i hi _ ⟨j,hj,rfl⟩
    change j < 8 at hj
    rw [BitVec.add_assoc (_ + 37832#64),← BitVec.ofNat_add]
    exact v.literalRead _ (caller_region_contains_offset _ v.placed.pool (8 * i+j)
      (by change 8 * i+j < 48;omega))
  · simpa using v.writes 0 6 (by decide)

theorem Access.freeze (v : Access o a) (stable : ∀ p, ¬(layoutAt o).area.Contains p →
    ¬(output o).Contains p → (byteView t.mem).cells p = (byteView o.mem).cells p) :
    loaded instructions o.rip t := by
  intro j fit
  let p := o.rip + BitVec.ofNat 64 j
  have ro := v.auth.separate p (v.auth.code j fit).2
  have eq : t.mem.read p = o.mem.read p := by
    simpa [byteView,Arm64.Memory.ofFn] using stable p (fun h => ro (v.stackWrite p h).2)
      (fun h => ro (v.outputWrite p h).2)
  change UInt8.ofBitVec (t.mem.read p) = _
  rw [eq];exact v.code j fit

theorem Access.encoded (v : Access o a) {p : G2} (h : Encoded o p t) :
    loaded instructions o.rip t := by
  apply v.freeze
  intro x off dst
  have g := v.placed.good
  exact (h.frame x (fun hit => off (g.child_inside x hit)) (fun hit => off (v.inside x hit)) dst).trans
    ((saved_frame o g).outside g x off)

theorem Access.final (v : Access o a) : FinishResources o a :=
  ⟨v.placed,v.auth,fun h => v.freeze h.result.post.frame,v.returnPC,v.linkValid,
    fun p h => ⟨fun hit => v.linkStack p ⟨h,hit⟩,fun hit => v.linkOut p ⟨h,hit⟩⟩,v.returnReads⟩

#print axioms Access.savedInside
#print axioms Access.headerWord
#print axioms Access.returnReads
#print axioms Access.writes
#print axioms Access.initRights
#print axioms Access.freeze
#print axioms Access.encoded
#print axioms Access.final

end Crypto.BlsAggregate.X86_64
