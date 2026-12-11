import Proofs.Ed25519PointAdd.RISCV64SlotAreas

namespace Crypto.Ed25519.PointAdd.RISCV64
set_option maxRecDepth 8192

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside alignedOffset)
open Crypto.Ed25519.PointEncode.RISCV64 (areaAccess)
open Crypto.Poly1305.RISCV64 (execute loaded Op reservedStack)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def stageEnd (i : Cursor) : Nat := callStart i + ((callCode i).map Op.width).sum

def called (i : Cursor) (s : CPU) : CPU := execute (callCode i) s

 theorem calledRegisters (s : CPU) (i : Cursor) : CallRegisters s (called i s) i := callRegisters s i

theorem StageBoundary.arguments {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) :
    (called i s).reg 10#5 = SlotAddress base s (stage i).left ∧
    (called i s).reg 11#5 = SlotAddress base s (stage i).right ∧
    (called i s).reg 12#5 = SlotAddress base s (stage i).dst := by
  have b : s.pc - BitVec.ofNat 64 (callStart i) = base := by rw [h.pc, BitVec.add_sub_cancel]
  have r := calledRegisters s i
  exact ⟨b ▸ r.left, b ▸ r.right, b ▸ r.result⟩

theorem StageBoundary.enterPC {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : (called i s).pc = childBase base (stage i).operation := by
  have positive : callStart i ≤ fieldOffset (stage i).operation := by fin_cases i <;> decide +kernel
  rw [(calledRegisters s i).pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le positive]
  rfl

theorem StageBoundary.childText {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : Operation) :
    CallerText (childInstructions op) (childBase base op) (childRegion base op).bytes (called i s) := by
  have same := (calledRegisters s i).memory
  have t := h.child op
  exact ⟨by simpa only [loaded, same] using t.loaded, t.ram, same.symm ▸ t.exec, t.length⟩

theorem StageBoundary.childAlignment {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (_ : StageBoundary c s i) (op : Operation) : (childBase base op).toNat % 8 = 0 :=
  alignedOffset _ _ c.aligned (by cases op <;> decide)

theorem StageBoundary.enterAligned {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : ((called i s).reg 2#5).toNat % 16 = 0 := by
  rw [(calledRegisters s i).stack, h.stack]
  change (c.cpu.reg 2#5 - 688#64).toNat % 16 = 0
  rw [BitVec.sub_eq_add_neg]
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have aligned := c.stackAligned
  have offset : (-688#64).toNat % 16 = 0 := by decide
  omega

theorem StageBoundary.link {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : (called i s).reg 1#5 = base + BitVec.ofNat 64 (stageEnd i) := by
  rw [(calledRegisters s i).link, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem StageBoundary.linkEven {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : ((called i s).reg 1#5).toNat % 2 = 0 := by
  rw [h.link]
  exact forwardEven _ _ (by have := c.aligned; omega) (by fin_cases i <;> decide +kernel)

theorem StageBoundary.scratchInside {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {p : Addr}
    (inside : (⟨s.reg 2#5 - 64#64, 64⟩ : Region).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [h.scratchAddress] at inside
  have geom : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by simp [slice]
  exact slice_inside c.stack.ram.noWrap (by decide : 0 + 64 ≤ 752) (by decide) p (geom ▸ inside)

theorem StageBoundary.resultCode {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : Operation) :
    (fieldRegion (SlotAddress base s (stage i).dst)).Disjoint (childRegion base op) := by
  intro p z
  have part : shared base c.cpu p := .inr (.inl ⟨op, z.2⟩)
  rcases h.slotInside (stage_slots i).2.2.1 (destination_private i) p z.1 with stk | out
  · exact c.stackShared p stk part
  · exact c.outputShared p out part

theorem StageBoundary.mulScratch {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) :
    ByteArea (called i s) ((called i s).reg 2#5 - 64#64) 64 := by
  have regs := calledRegisters s i
  have a := h.scratch
  rw [regs.stack]
  exact ⟨a.ram, a.aligned, fun j hj => regs.memory.symm ▸ a.read j hj, fun j hj => regs.memory.symm ▸ a.write j hj⟩

private theorem StageBoundary.slotReadable {base : Addr} {c : Invocation base} {s : CPU}
    {i : Cursor} (h : StageBoundary c s i) {v : Slot} (valid : v.Valid)
    (kind : (∃ off, v = .local off) ∨ v = .coefficient) (p : Addr)
    (inside : (fieldRegion (SlotAddress base s v)).Contains p) : s.mem.canRead p 1 = true := by
  rcases kind with ⟨off, rfl⟩ | rfl
  · exact h.localReadable valid p inside
  · exact h.coefficientReadable p inside

private theorem operandPlacements (i : Cursor) :
    ((∃ off, (stage i).left = .local off) ∨ (stage i).left = .coefficient) ∧
    ((∃ off, (stage i).right = .local off) ∨ (stage i).right = .coefficient) := by
  fin_cases i <;> constructor <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl

theorem StageBoundary.leftRead {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (p : Addr) (inSlot : (fieldRegion (SlotAddress base s (stage i).left)).Contains p) :
    s.mem.canRead p 1 = true :=
  h.slotReadable (stage_slots i).1 (operandPlacements i).1 p inSlot

theorem StageBoundary.rightRead {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (p : Addr) (inSlot : (fieldRegion (SlotAddress base s (stage i).right)).Contains p) :
    s.mem.canRead p 1 = true :=
  h.slotReadable (stage_slots i).2.1 (operandPlacements i).2 p inSlot

end Crypto.Ed25519.PointAdd.RISCV64
