import Proofs.KzgFrInverse.RISCVInitValues
import Proofs.KzgFrInverse.RISCVLoop

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

theorem Invocation.operand_contains {base : Addr} (c : Invocation base) (p : Addr)
    (h : (operandSlots c.cpu).Contains p) : (totalStack c.cpu).Contains p :=
  regionSlice_inside _ 0 144 c.stack_extent (by change 144 ≤ 368; decide) p h

private theorem bit_at_byte (m : Arm64.Memory) (p : Addr) :
    (Access.read p .byte).permitted m = m.canRead p 1 ∧ (Access.write p .byte).permitted m = m.canWrite p 1 := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one]

theorem Invocation.memory_word_after_setup {base : Addr} (c : Invocation base)
    (region : Region) (extent : region.Valid) (apart : (totalStack c.cpu).Disjoint region) (off : Nat)
    (fits : off + 8 ≤ region.bytes) :
    (readyScan c.cpu).mem.read64 (region.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (region.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply c.scan_cell
  intro stack
  exact apart _ ⟨stack, caller_region_contains_offset _ extent _ (by have := i.isLt; omega)⟩

attribute [local irreducible] readyScan powerFrame
theorem Invocation.initial_resources {base : Addr} (c : Invocation base) :
    RoundResources base (readyScan c.cpu) := by
  let s := readyScan c.cpu
  have path := c.initialize
  obtain ⟨pc, count, stack, dst, exponent⟩ := c.scan_registers
  have currentStack : s.reg 2#5 = (powerFrame c.cpu).reg 2#5 := stack
  have pointer : exponentArea s = linkedExponent base :=
    congrArg (fun a => (⟨a, 32⟩ : Region)) (exponent.trans (power_frame_register c.pc).2.2)
  have stackRange : roundStack s = operandSlots c.cpu := c.round_stack_range
  have inside (p : Addr) (h : (roundStack s).Contains p) := c.operand_contains p (stackRange ▸ h)
  have canRead (p : Addr) (h : c.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
    have preserved := path.keeps_access (.read p .byte) (by rwa [(bit_at_byte c.cpu.mem p).1])
    rwa [(bit_at_byte s.mem p).1] at preserved
  have canWrite (p : Addr) (h : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
    have preserved := path.keeps_access (.write p .byte) (by rwa [(bit_at_byte c.cpu.mem p).2])
    rwa [(bit_at_byte s.mem p).2] at preserved
  have pool (off : Nat) (fits : off + 8 ≤ 40) :=
    c.memory_word_after_setup (modulusArea base) c.poolExtent c.stackPool off fits
  have memory : RoundMemory base s := by
    refine ⟨?_, currentStack.symm ▸ c.local_stack_aligned,
      fun p h => canRead p (c.stackRead p (inside p h)), fun p h => canWrite p (c.stackWrite p (inside p h)),
      c.poolExtent, c.poolAligned, fun p h => c.stackPool p ⟨inside p h.1, h.2⟩,
      fun p h => canRead p (c.poolRead p h), ?_, ?_, ?_, ?_⟩
    · rw [stackRange]
      exact regionSlice_valid _ 0 144 c.stack_extent (by change 144 ≤ 368; decide)
    · have same := block_read_same (modulusArea base) c.poolExtent (by change 32 ≤ 40; decide)
        (m := s.mem) (n := c.cpu.mem) (fun p h => c.scan_cell p (fun onStack => c.stackPool p ⟨onStack, h⟩))
      exact same.trans c.modulusMatch
    · exact (pool 32 (by decide)).trans c.inverseMatch
    · exact c.setup_values.1.symm ▸ encoded_canonical Fr.one
    · exact c.setup_values.2.symm ▸ encoded_canonical (originalFr c.cpu)
  refine ⟨memory, path.keeps_code c.code, path.keeps_exec (c.code_grants .power), path.keeps_exec (c.code_grants .multiply),
    pointer.symm ▸ c.exponentExtent, pointer.symm ▸ c.exponentAligned,
    fun p h => c.stackExponent p ⟨inside p h.1, pointer ▸ h.2⟩,
    fun p h => canRead p (c.exponentRead p (pointer ▸ h)), ?_⟩
  intro i
  change s.mem.read64 ((exponentArea s).base + _) = _
  rw [pointer]
  exact (c.memory_word_after_setup (linkedExponent base) c.exponentExtent c.stackExponent (8 * i.val)
    (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (c.exponentMatch i)

def roundStart (s : CPU) := afterScan (readyScan s)

def bodyOutput (s : CPU) := runRounds 255 (roundStart s)

def bodyEvents (s : CPU) : List (List Access) := scanEvents (readyScan s) ++ loopEvents 255 (roundStart s)

theorem scan_keeps (s : CPU) (r : Reg) (index : r ≠ 19#5) (temporary : r ≠ 5#5) :
    (afterScan s).reg r = s.reg r := by
  have latch (u : CPU) : (runLatch TestSite.scan.displacement u).reg r = u.reg r := by
    apply run_keeps_register TestSite.scan.latch
    have slots : TestSite.scan.latch.map Crypto.X25519.Invert.RISCV64.Op.registerTarget = [some 19#5, none] := by decide
    have legal : (TestSite.scan.latch.map Crypto.X25519.Invert.RISCV64.Op.registerTarget).all (· != some r) = true := by
      rw [slots]
      simp [Ne.symm index]
    simpa only [List.all_map, Function.comp_def] using legal
  exact (TestSite.scan.control_keeps (afterScanBack s) r temporary).trans
    ((latch (afterFirstScan s)).trans (TestSite.scan.control_keeps s r temporary))

structure BodyResult (base : Addr) (s : CPU) : Prop where
  trace : LinkedReplay base (readyScan s) (bodyEvents s) (bodyOutput s)
  resources : RoundResources base (bodyOutput s)
  frame : RoundFrame (readyScan s) (bodyOutput s)
  pc : (bodyOutput s).pc = powerBase base + 0xb2#64
  stack : (bodyOutput s).reg 2#5 = s.reg 2#5 - 288#64
  destination : (bodyOutput s).reg 9#5 = s.reg 10#5
  output : (readLimbs (bodyOutput s).mem (accumulator (bodyOutput s))).value = encodeValue (Fr.inverse (originalFr s))

theorem Invocation.body {base : Addr} (c : Invocation base) : BodyResult base c.cpu := by
  let s := readyScan c.cpu
  let t := roundStart c.cpu
  obtain ⟨pc, count, sp, dst, _⟩ := c.scan_registers
  obtain ⟨scan, resources, position, index⟩ := scan_path c.initial_resources pc count
  have noWrite : t.mem = s.mem := (scan_effect s count c.initial_resources.exponent).2.2
  have stack : t.reg 2#5 = s.reg 2#5 := scan_keeps s _ (by decide) (by decide)
  have preserved : t.reg 9#5 = s.reg 9#5 := scan_keeps s _ (by decide) (by decide)
  have value : (readLimbs t.mem (accumulator t)).value = encodeValue Fr.one := by
    rw [noWrite, show accumulator t = accumulator s from stack]
    exact c.setup_values.1
  have copied : (readLimbs t.mem (copyAddress t)).value = encodeValue (originalFr c.cpu) := by
    rw [noWrite, show copyAddress t = copyAddress s from congrArg (· + 32#64) stack]
    exact c.setup_values.2
  obtain ⟨loop, grants, frame, exit, afterStack, afterDst, answer⟩ :=
    resources.power_result position index (originalFr c.cpu) copied value
  have scanFrame : RoundFrame s t := fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) noWrite
  exact ⟨scan.append loop, grants, scanFrame.trans frame stack, exit,
    afterStack.trans (stack.trans (sp.trans (power_frame_sp c.pc))),
    afterDst.trans (preserved.trans (dst.trans (power_frame_register c.pc).1)), answer⟩

end Crypto.Kzg.FrInverse.RISCV64
