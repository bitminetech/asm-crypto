import Proofs.P256PointLoad.X86Arithmetic
import Proofs.Secp256k1LiftX.X86Windows
import Proofs.Secp256k1PointAdd.X86Resources

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldCode fieldInputs LeafOperands)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (fieldRead MulFootprints)
open Crypto.P256.ModMul.X86_64 (scratchRegion linkRegion resultRegion leftRegion rightRegion tableRegion)

open Crypto.X86_64 (byteView byteView_read64)

def childFrame (s : Cpu) := regionSlice (stackBuffer s) 160 56

theorem Invocation.child_nested {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (p : Val) (hit : (childFrame s).Contains p) :
    (nestedStack s).Contains p := by
  have fit : (stackBuffer s).base.toNat + 464 ≤ 2^64 := c.stackRead.extent
  unfold childFrame regionSlice Region.Contains at hit
  unfold nestedStack regionSlice Region.Contains
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hit ⊢
  omega

theorem link_address {base : Val} {i : CallIndex} {s u v : Cpu} (regs : Registers base s u)
    (entry : EnteredCall i base u v) : v.regs.get .rsp = (returnSlot s).base := by
  rw [entry.stack,regs.stack,locals_base,BitVec.sub_sub]
  unfold returnSlot stackBuffer
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem scratch_address {base : BitVec 64} {i : CallIndex} {s u v : Cpu} (regs : Registers base s u)
    (entry : EnteredCall i base u v) : Crypto.HMACSHA256.X86_64.savedBase v = (scratch s).base := by
  unfold Crypto.HMACSHA256.X86_64.savedBase scratch stackBuffer
  rw [entry.stack,regs.stack,locals_base,BitVec.sub_sub,BitVec.sub_sub,stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem field_read (v : Cpu) (r : GPR) : fieldRead v r = readLimbs v.mem (v.regs.get r) := by
  unfold fieldRead
  rw [Crypto.P256.PointLoad.X86_64.field_read_view,native_read_view]

theorem Invocation.field_inputs {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v : Cpu} {i : CallIndex}
    (e : Engine base s u (before (keyX s) i)) (entry : EnteredCall i base u v)
    (addr : Addresses base s v i) (op : FieldOp) :
    fieldInputs op v := by
  have val := addr.values (c.prepared e entry)
  have leftBound : (readLimbs v.mem (v.regs.get .rdi)).value < (readLimbs v.mem (v.regs.get .rdx)).value := by
    rw [val.leftWord,val.modulus]; exact val.leftBound
  have rightBound : (readLimbs v.mem (v.regs.get .rsi)).value < (readLimbs v.mem (v.regs.get .rdx)).value := by
    rw [val.rightWord,val.modulus]; exact val.rightBound
  have linkValid : (returnSlot s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
  have linkWithin : ∀ p, (returnSlot s).Contains p → (nestedStack s).Contains p := by
    intro p hit
    have fit : (stackBuffer s).base.toNat + 464 ≤ 2^64 := c.stackRead.extent
    unfold returnSlot regionSlice Region.Contains at hit
    unfold nestedStack regionSlice Region.Contains
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hit ⊢
    omega
  have nearMod (iWord : Fin 32) : 32 ≤ (v.regs.get .rdx + BitVec.ofNat 64 iWord.val - v.regs.get .rcx).toNat := by
    have inside := caller_region_contains_offset _ c.table.extent iWord.val (by change iWord.val < 104; omega)
    rw [addr.table, addr.result]
    exact caller_outside_delta _ (c.work_valid.slot (plan i).result) _
      (fun hit => c.storage_valid.slotDisjoint (plan i).result _ c.stackTable c.outputTable _ ⟨hit, inside⟩)
  have nearLink (iWord : Fin 8) : 32 ≤ (v.regs.get .rsp + BitVec.ofNat 64 iWord.val - v.regs.get .rcx).toNat := by
    rw [link_address e.regs entry, addr.result]
    have inside := caller_region_contains_offset _ linkValid iWord.val (by change iWord.val < 8; omega)
    exact caller_outside_delta _ (c.work_valid.slot (plan i).result) _
      (fun hit => c.storage_valid.nestedSlot (plan i).result _ ⟨linkWithin _ inside, hit⟩)
  have leaf : LeafOperands v := ⟨entry.live,by rw [field_read,field_read]; exact leftBound,by rw [field_read,field_read]; exact rightBound,nearMod,nearLink,
    by rw [entry.link]; exact c.callReturn i⟩
  cases op with
  | add | sub => exact leaf
  | mul =>
    refine ⟨?_, by rw [field_read,field_read]; exact rightBound, by rw [field_read,val.modulus,val.inverse]; constructor <;> decide +kernel⟩
    have saved := scratch_address e.regs entry
    have full : Crypto.P256.ModMul.X86_64.stackRegion (reordered v) = childFrame s :=
      congrArg (fun p => Region.mk p 56) saved
    have frame : scratchRegion (reordered v) = scratch s :=
      congrArg (fun p => Region.mk p 48) saved
    have tableFit : (regionSlice (modulusTable base) 0 40).Valid :=
      regionSlice_valid _ _ _ c.table.extent (by change 0 + 40 ≤ 104; decide)
    have tableWithin := regionSlice_inside (modulusTable base) 0 40 c.table.extent (by change 0 + 40 ≤ 104; decide)
    have outRegion : resultRegion (reordered v) = (work s).slot (plan i).result := by
      unfold resultRegion
      change (⟨v.regs.get .rcx, 32⟩ : Region) = _
      rw [addr.result]
      rfl
    have leftArea : leftRegion (reordered v) = (work s).slot (plan i).left := by
      unfold leftRegion
      change (⟨v.regs.get .rdi, 32⟩ : Region) = _
      rw [addr.left]
      rfl
    have rightArea : rightRegion (reordered v) = (storage base s).operand (plan i).right := by
      unfold rightRegion
      change (⟨v.regs.get .rsi, 32⟩ : Region) = _
      rw [addr.right]
      exact congrArg (Region.mk _) (c.storage_valid.width _).symm |>.trans (by rfl)
    have modArea : tableRegion (reordered v) = regionSlice (modulusTable base) 0 40 := by
      unfold tableRegion
      change (⟨v.regs.get .rdx, 40⟩ : Region) = _
      rw [addr.table]
      simp [regionSlice]
    refine ⟨?_,frame.symm ▸ c.scratch_valid,outRegion.symm ▸ c.work_valid.slot _,
      leftArea.symm ▸ c.work_valid.slot _,rightArea.symm ▸ c.storage_valid.operand _,
      modArea.symm ▸ tableFit,?_,?_,?_,?_⟩
    · rw [full]; exact regionSlice_valid _ _ _ c.stackRead.extent (by change 160 + 56 ≤ 464; decide)
    · rw [full,outRegion]
      exact disjoint_subsets (c.storage_valid.nestedSlot _) c.child_nested (fun _ h => h)
    · rw [frame,leftArea]
      exact disjoint_subsets (c.storage_valid.nestedSlot _) c.scratch_nested (fun _ h => h)
    · rw [frame,rightArea]
      exact disjoint_subsets (c.storage_valid.nestedOperand _) c.scratch_nested (fun _ h => h)
    · rw [frame,modArea]
      exact disjoint_subsets c.stackTable (fun p h => c.storage_valid.nested p (c.scratch_nested p h)) tableWithin

end Crypto.Secp256k1.LiftX.X86_64
