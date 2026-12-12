import Proofs.Ed25519Expand.RISCV64ABI
import Proofs.Ed25519Expand.RISCV64PrefixAdmission
import Proofs.Ed25519Expand.Memory
import Proofs.Ed25519PublicKey.RISCV64ReboundSeedAdmission
import Proofs.SHA512OneShot.RISCV64Observed

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write caller_region_read caller_outside_delta read8_of_cell)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace forwardEven)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow caller_enter_execution reservedStack savedBase)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Blocks.RISCV64.Caller (LinkedImage)
open Crypto.SHA512OneShot (memoryView PermissionView)

def shaBase (base : Addr) : Addr := base - 3920#64

def memory (base : Addr) (s : CPU) : Memory :=
  ⟨⟨s.reg 10#5, 32⟩, ⟨s.reg 11#5, 64⟩, stackRegion (s.reg 2#5) 1360,
    ⟨base, 138⟩, ⟨shaBase base, 3032⟩, ⟨shaBase base, 3032⟩⟩

structure Invocation (base : Addr) where
  cpu : CPU
  seed : Vector UInt8 32
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine cpu
  pc : cpu.pc = base
  aligned : base.toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  seedAlign : (cpu.reg 10#5).toNat % 8 = 0
  digestAlign : (cpu.reg 11#5).toNat % 8 = 0
  space : 1360 ≤ (cpu.reg 2#5).toNat
  frameRAM : RAMWindow (cpu.reg 2#5 - 1360#64) 1360
  seedRAM : RAMWindow (cpu.reg 10#5) 32
  outputRAM : RAMWindow (cpu.reg 11#5) 64
  shaRAM : RAMWindow (shaBase base) 3032
  layout : (memory base cpu).Layout
  grants : PermissionView (memory base cpu).policy cpu.mem
  seedBytes : ∀ i : Fin 32, cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  code : CallerText expandImage base 138 { cpu with mem := memoryView (memory base cpu).policy cpu.mem }
  shaCode : LinkedImage (shaBase base) { cpu with mem := memoryView (memory base cpu).policy cpu.mem }

abbrev Invocation.memory {base} (c : Invocation base) := Crypto.Ed25519.Expand.RISCV64.memory base c.cpu
abbrev Invocation.view {base} (c : Invocation base) : CPU :=
  { c.cpu with mem := memoryView c.memory.policy c.cpu.mem }

theorem Invocation.scoped {base} (c : Invocation base) :
    ∀ mem, ScopedPermissions c.memory.scope (memoryView c.memory.policy mem) :=
  fun mem => let rights := c.memory.scoped c.layout mem; ⟨rights.read, rights.execute, rights.write⟩

theorem Invocation.saveStack {base} (c : Invocation base) :
    (expandSave c.view).reg 2#5 = c.view.reg 2#5 - 176#64 := by
  unfold expandSave CPU.reg
  rw [(caller_enter_execution c.view 64).1]
  change (c.view.put 2#5 (reservedStack c.view 64)).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl]
  rfl

private theorem Invocation.offsetStack {base} (c : Invocation base) :
    reservedStack c.view 64 = c.view.reg 2#5 - 1360#64 + 1184#64 :=
  (congrArg Region.base (stackRegion_slice (c.view.reg 2#5) 1360 1184 56 (by decide))).symm

theorem Invocation.prefixText {base} (c : Invocation base) : ExpandPrefixAdmission c.view := by
  refine ⟨c.pc.symm ▸ (show base.toNat % 2 = 0 from by have := c.aligned; omega),
    c.pc.symm ▸ c.code, ⟨?_, ?_, ?_, c.seedRAM⟩⟩
  · intro off fit align
    change (((reservedStack c.view 64 + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      c.view.mem.canWrite (reservedStack c.view 64 + BitVec.ofNat 64 off) 8) = true
    have off8 : off + 8 ≤ 176 := by omega
    have addr : (reservedStack c.view 64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
      rw [c.offsetStack, BitVec.add_assoc, ← BitVec.ofNat_add]
      have bottom := stackRegion_aligned (c.view.reg 2#5) 1360 c.stackAlign (by decide) c.space
      have valid : (c.view.reg 2#5 - 1360#64).toNat + 1360 ≤ 2^64 := c.layout.frameValid
      have pos : (c.view.reg 2#5 - 1360#64).toNat + (1184 + off) < 2^64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1184 + off < 2^64), Nat.mod_eq_of_lt pos]
      change (c.view.reg 2#5 - 1360#64).toNat % 16 = 0 at bottom
      omega
    rw [beq_iff_eq.mpr addr, Bool.true_and, c.offsetStack, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ c.layout.frameValid (fun p h => c.memory.writeOne c.layout _ p (.inr h))
      (1184 + off) 8 (by change 1184 + off + 8 ≤ 1360; omega)
  · rw [c.offsetStack]
    exact c.frameRAM.offset (k := 1184) (size := 176) (by decide) (by decide)
  · intro off fit align
    change (((c.view.reg 10#5 + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      c.view.mem.canRead (c.view.reg 10#5 + BitVec.ofNat 64 off) 8) = true
    have root : (c.view.reg 10#5).toNat % 8 = 0 := c.seedAlign
    have valid : (c.view.reg 10#5).toNat + 32 ≤ 2^64 := c.layout.seedValid
    have addr : (c.view.reg 10#5 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
      have noWrap : (c.view.reg 10#5).toNat + off < 2^64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
        Nat.mod_eq_of_lt noWrap]
      omega
    rw [beq_iff_eq.mpr addr, Bool.true_and]
    exact caller_region_read _ _ c.layout.seedValid (fun p h => c.memory.readOne c.layout _ p (.inl (.inl h))) off 8 (by change off + 8 ≤ 32; omega)

def Invocation.placement {base} (c : Invocation base) : ExpandSetupPlacement c.view :=
  expandSetup_fromCaller c.view c.prefixText

theorem Invocation.encoding {base} (c : Invocation base) : ExpandSeedPlacement (expandSave c.view) c.seed := by
  let frame := c.memory.frame
  have same := expandSave_source c.view
  have bottom : (expandSave c.view).reg 2#5 = c.view.reg 2#5 - 176#64 := c.saveStack
  have sliceBase (off n : Nat) (fits : off ≤ 1360) :
      (regionSlice frame off n).base = c.view.reg 2#5 - BitVec.ofNat 64 (1360 - off) :=
    congrArg Region.base (stackRegion_slice (c.view.reg 2#5) 1360 off n fits)
  have away (off n : Nat) (fits : off + n ≤ 1360) (i : Fin 32) :
      n ≤ (c.view.reg 10#5 + BitVec.ofNat 64 i.val - (regionSlice frame off n).base).toNat := by
    let p := c.view.reg 10#5 + BitVec.ofNat 64 i.val
    have seedAt : c.memory.seed.Contains p :=
      caller_region_contains_offset _ c.layout.seedValid i.val i.isLt
    exact caller_outside_delta (regionSlice frame off n) (regionSlice_valid _ _ _ c.layout.frameValid fits) p
      (fun hit => c.layout.seedFrame p ⟨seedAt, regionSlice_inside _ _ _ c.layout.frameValid fits p hit⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [same]
    have outside := away 1248 104 (by decide) i
    rw [sliceBase 1248 104 (by decide)] at outside
    have memory := (caller_enter_execution c.view 64).2.2
    exact (read8_of_cell _ ((congrArg (fun m : Arm64.Memory => m.cells _) memory).trans
      (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ outside))).trans (c.seedBytes i)
  · intro i
    rw [same, bottom]
    have outside := away 1184 24 (by decide) i
    rw [sliceBase 1184 24 (by decide)] at outside
    exact outside
  · intro i j
    rw [same, bottom, BitVec.add_assoc, ← BitVec.ofNat_add]
    let byte : Fin 32 := ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    have sep := away 1208 32 (by decide) byte
    rw [sliceBase 1208 32 (by decide)] at sep
    have addr : (c.view.reg 2#5 - 176#64 + 24#64) = c.view.reg 2#5 - 152#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [addr]
    exact sep

end Crypto.Ed25519.Expand.RISCV64
