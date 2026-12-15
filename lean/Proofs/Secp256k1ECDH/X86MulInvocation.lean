import Proofs.Secp256k1ECDH.X86StagedLimbs
import Proofs.Secp256k1PointMul.X86Native

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (Readable Writable view_cells)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

structure Placement (base : Val) (a : Authority) (s : Cpu) : Prop where
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  stackAvailable : 1264 ≤ (s.regs.get .rsp).toNat
  canonicalCode : ∀ off : Nat, off ≤ ECDHImage.X86_64.affineTarget + 0x1600 →
    canonical (base + BitVec.ofNat 64 off) = true
  mulExtents : ∀ r, (PointMul.X86_64.codeRegion (mulBase base) r).Valid
  tableReadonly : ∀ p, (constants base).Contains p → ¬a.writable p

theorem read_slice {a : Authority} {r : Region} (read : Readable a r) (off n : Nat)
    (fits : off + n ≤ r.bytes) : Readable a (regionSlice r off n) :=
  ⟨regionSlice_valid _ _ _ read.valid fits, fun p here => read.grant p (regionSlice_inside _ _ _ read.valid fits p here)⟩

theorem write_slice {a : Authority} {r : Region} (write : Writable a r) (off n : Nat)
    (fits : off + n ≤ r.bytes) : Writable a (regionSlice r off n) :=
  ⟨regionSlice_valid _ _ _ write.valid fits, fun p here => write.grant p (regionSlice_inside _ _ _ write.valid fits p here)⟩

theorem enter_mul {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (yes : valid (inputValue s) = true) : ChildEntered .multiply base (mulPrepared s) (mulEntered s) :=
  Child.multiply.entry (prepare_mul c yes).pc (prepare_mul c yes).live
    (place.canonicalCode _ (by decide +kernel))

theorem call_stack {s t : Cpu} (sp : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    t.regs.get .rsp - 8#64 = (frame s).base + 912#64 := by
  rw [sp]
  change s.regs.get .rsp - 344#64 - 8#64 = s.regs.get .rsp - 1264#64 + 912#64
  bv_omega

theorem child_regions {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (place : Placement base a s) (yes : valid (inputValue s) = true) :
    PointMul.X86_64.frame (mulEntered s) = regionSlice (frame s) 0 912 ∧
    PointMul.X86_64.returnSlot (mulEntered s) = regionSlice (frame s) 912 8 ∧
    PointMul.X86_64.exponent (mulEntered s) = regionSlice (frame s) 920 32 ∧
    PointMul.X86_64.input (mulEntered s) = regionSlice (frame s) 952 96 ∧
    PointMul.X86_64.output (mulEntered s) = regionSlice (frame s) 1048 96 := by
  have e := enter_mul c place yes
  have prep := prepare_mul c yes
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold PointMul.X86_64.frame frame stackRegion regionSlice
    apply congrArg (fun p => (⟨p, 912⟩ : Region))
    rw [e.stack, prep.stack]
    change s.regs.get .rsp - 344#64 - 8#64 - 912#64 = s.regs.get .rsp - 1264#64 + 0#64
    bv_omega
  · exact congrArg (fun p => (⟨p, 8⟩ : Region)) (e.stack.trans (call_stack prep.stack))
  · exact congrArg (fun p => (⟨p, 32⟩ : Region)) (e.first.trans (local_address prep.stack 0))
  · exact congrArg (fun p => (⟨p, 96⟩ : Region)) ((e.second rfl).trans (local_address prep.stack 32))
  · exact congrArg (fun p => (⟨p, 96⟩ : Region)) (e.result.trans (local_address prep.stack 128))

theorem mul_table (base : Val) :
    PointMul.X86_64.tableAt (mulBase base) = regionSlice (constants base) 0 304 := by
  unfold PointMul.X86_64.tableAt mulBase constants regionSlice
  change (⟨base + 4384#64 + 4360#64, 304⟩ : Region) = ⟨base + 8744#64 + 0#64, 304⟩
  rw [BitVec.add_zero, BitVec.add_assoc]
  rfl

theorem mul_entry_outside {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (yes : valid (inputValue s) = true) (p : Val) (outside : ¬(frame s).Contains p) :
    (byteView (mulEntered s).mem).cells p = (byteView s.mem).cells p := by
  have e := enter_mul c place yes
  have prep := prepare_mul c yes
  have v := regionSlice_valid _ 912 8 c.stackWrite.valid (by change 920 ≤ 1264; decide)
  have away : ¬(regionSlice (frame s) 912 8).Contains p :=
    fun hit => outside (regionSlice_inside _ 912 8 c.stackWrite.valid (by change 920 ≤ 1264; decide) p hit)
  have dist := caller_outside_delta _ v p away
  have prior := setup_outside c yes p outside
  have noChange := (native_gate c).memory
  rw [noChange] at prior
  rw [e.memory, call_stack prep.stack, byteView_write64]
  exact (write64_cells_outside _ _ _ _ dist).trans (prior.trans (view_cells _ _ p (c.facts.outside p outside)))

theorem mul_child_invocation {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (lit : TableValues base s) (place : Placement base a s) (yes : valid (inputValue s) = true) :
    PointMul.X86_64.Invocation (mulBase base) a (mulEntered s) := by
  have e := enter_mul c place yes
  have prep := prepare_mul c yes
  obtain ⟨fr, ret, key, gen, dst⟩ := child_regions c place yes
  have table := mul_table base
  have tabBase : (PointMul.X86_64.tableAt (mulBase base)).base = (constants base).base := by
    rw [table]
    exact BitVec.add_zero _
  have path := mul_call_replay c yes
  have same p (holds : (constants base).Contains p) :=
    mul_entry_outside c place yes p (fun hit => c.frameTable p ⟨hit, holds⟩)
  have asRead (off : Nat) (fit : off + 32 ≤ 400) := read_limbs_on c.tableRead.valid same off fit
  have prime := asRead 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at prime
  have inv := read_word_on c.tableRead.valid same 32 (by change 40 ≤ 400; decide)
  have insideFrame (off n : Nat) (fits : off + n ≤ 1264) :=
    regionSlice_inside (frame s) off n c.stackRead.valid fits
  have insideTable := regionSlice_inside (constants base) 0 304 c.tableRead.valid
    (by change 304 ≤ 400; decide)
  have alignment (off n : Nat) (ok : off % 8 = 0) :
      (regionSlice (frame s) off n).base.toNat % 8 = 0 := by
    have h := place.aligned
    simp only [frame, regionSlice, stackRegion, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have apart (off n off' n' : Nat) (sep : off + n ≤ off') (fit : off' + n' ≤ 1264) :=
    regionSlices_disjoint (frame s) off n off' n' c.stackRead.valid sep fit
  refine
    { pc := e.pc
      live := e.live
      aligned := ?_
      separate := by rw [dst, gen]; exact fun p h => apart 952 96 1048 96 (by decide) (by decide) p h.symm
      separateScalar := by rw [dst, key]; exact fun p h => apart 920 32 1048 96 (by decide) (by decide) p h.symm
      inputAligned := by rw [gen]; exact alignment 952 96 (by decide)
      scalarAligned := by rw [key]; exact alignment 920 32 (by decide)
      targetAligned := by rw [dst]; exact alignment 1048 96 (by decide)
      inputRead := by rw [gen]; exact read_slice c.stackRead 952 96 (by change 1048 ≤ 1264; decide)
      exponentRead := by rw [key]; exact read_slice c.stackRead 920 32 (by change 952 ≤ 1264; decide)
      outputWrite := by rw [dst]; exact write_slice c.stackWrite 1048 96 (by change 1144 ≤ 1264; decide)
      stackRead := by rw [fr]; exact read_slice c.stackRead 0 912 (by change 912 ≤ 1264; decide)
      stackWrite := by rw [fr]; exact write_slice c.stackWrite 0 912 (by change 912 ≤ 1264; decide)
      returnRead := by rw [ret]; exact read_slice c.stackRead 912 8 (by change 920 ≤ 1264; decide)
      returnCanonical := by rw [e.link]; exact place.canonicalCode _ (by decide +kernel)
      tableRead := by rw [table]; exact read_slice c.tableRead 0 304 (by change 304 ≤ 400; decide)
      tableReadonly := by rw [table]; exact fun p h => place.tableReadonly p (insideTable p h)
      frameInput := by rw [fr, gen]; exact apart 0 912 952 96 (by decide) (by decide)
      frameExponent := by rw [fr, key]; exact apart 0 912 920 32 (by decide) (by decide)
      frameOutput := by rw [fr, dst]; exact apart 0 912 1048 96 (by decide) (by decide)
      frameTable := ?_
      frameReturn := by rw [fr, ret]; exact apart 0 912 912 8 (by decide) (by decide)
      outputReturn := by rw [dst, ret]; exact fun p h => apart 912 8 1048 96 (by decide) (by decide) p ⟨h.2, h.1⟩
      outputTable := ?_
      primeWord := by rw [tabBase, prime]; exact lit.prime
      inverseWord := by rw [tabBase, byteView_read64, inv, ← byteView_read64]; exact lit.inverse
      coefficientWord := by rw [tabBase, asRead 272 (by decide)]; exact lit.coefficient
      oneWord := ?_
      code := ?_
      executable := fun r => c.executable (.multiply r)
      extents := place.mulExtents
      canonicalCode := ?_ }
  · rw [e.stack, prep.stack]
    have adjust : s.regs.get .rsp - 344#64 - 8#64 = s.regs.get .rsp - 352#64 := by bv_omega
    rw [adjust, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, place.aligned]
    decide
  · rw [fr, table]
    exact disjoint_subsets c.frameTable (insideFrame 0 912 (by decide)) insideTable
  · rw [dst, table]
    exact disjoint_subsets c.frameTable (insideFrame 1048 96 (by decide)) insideTable
  · rw [tabBase, asRead 40 (by decide), lit.unit]
    decide +kernel
  · intro r
    have rights := c.executable (.multiply r)
    exact path.keeps_code ⟨rights.code, rights.separate⟩ (c.code (.multiply r))
  · intro n hn
    unfold mulBase
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact place.canonicalCode _ (by change 4384 + n ≤ 7120 + 5632; omega)

end Crypto.Secp256k1.ECDH.X86_64
