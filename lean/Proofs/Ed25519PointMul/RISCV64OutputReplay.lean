import Proofs.Ed25519PointMul.RISCV64Output

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.RISCV64 (CPU Addr Reg Access Width)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_write_of_bytes)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_write)
set_option maxRecDepth 12000

private theorem copyKeeps (s : CPU) (n : Nat) (r : Reg) (other : r ≠ 5#5) :
    (execute (copyCode n) s).reg r = s.reg r := by
  apply execute_keeps_register
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyCode, List.all_append, ih, Bool.true_and]
    change (!(some (5#5 : Reg) == some r) && (!(none == some r) && true)) = true
    simp [Ne.symm other]

private theorem copyData (s : CPU) (n : Nat) (a : Access)
    (present : a ∈ dataEvents (copyCode n) s) :
    ∃ i < n, a = .read (s.reg 2#5 + wordOffset i) .double ∨
      a = .write (s.reg 8#5 + wordOffset i) .double := by
  induction n with
  | zero => cases present
  | succ n ih =>
    rw [copyCode, dataEvents_append, List.mem_append] at present
    rcases present with early | late
    · obtain ⟨i, hi, eq⟩ := ih early
      exact ⟨i, by omega, eq⟩
    · let t := execute (copyCode n) s
      have data : dataEvents (copyPair n) t =
          [.read (t.reg 2#5 + wordOffset n) .double, .write (t.reg 8#5 + wordOffset n) .double] := by
        simp (config := {decide := true}) [copyPair, dataEvents, scalar, Op.accesses, Op.step,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
          Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
          Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      rw [data, show t.reg 2#5 = _ from copyKeeps s n 2 (by decide),
        show t.reg 8#5 = _ from copyKeeps s n 8 (by decide)] at late
      simp only [List.mem_cons, List.not_mem_nil, or_false] at late
      exact ⟨n, by omega, late⟩

theorem copyReplay {base : Addr} (c : Call base) {s : CPU} {prior : List (List Access)}
    (path : Trace base c.cpu c.start prior s) (ready : LoopBoundary c s 0) :
    Trace base c.cpu s (observePolyCode outputCode s) (copied s) := by
  have pc : s.pc = base + 254#64 := ready.pc
  have grant (a : Access) (found : a ∈ dataEvents outputCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [outputShape, dataEvents_append, List.mem_append] at found
    have first : a ∈ dataEvents (copyCode 16) s := found.elim id (fun impossible => by cases impossible)
    obtain ⟨i, hi, read | write⟩ := copyData s 16 a first
    · rw [read, ready.stack]
      let window := (c.currentStack path).slice 752 496 (by decide) (by decide) (by decide)
      let word := window.slice (8 * i) 8 (by omega) (by omega) (by decide)
      refine ⟨?_, word.ram⟩
      change ((((frameRegion c.cpu).base + wordOffset i).toNat % 8 == 0) &&
        s.mem.canRead ((frameRegion c.cpu).base + wordOffset i) 8) = true
      rw [show ((frameRegion c.cpu).base + wordOffset i).toNat % 8 = 0 from word.aligned,
        show s.mem.canRead ((frameRegion c.cpu).base + wordOffset i) 8 = true from word.readable]
      rfl
    · rw [write, ready.dest]
      have aligned : (wordOffset i).toNat % 8 = 0 := by
        rw [wordOffset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega)]
        omega
      refine ⟨?_, c.outputRAM.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
      change ((((outputRegion c.cpu).base + wordOffset i).toNat % 8 == 0) &&
        s.mem.canWrite ((outputRegion c.cpu).base + wordOffset i) 8) = true
      rw [aligned_add _ _ c.outputAligned aligned]
      simp only [beq_self_eq_true, Bool.true_and]
      apply caller_write_of_bytes
      intro j hj
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := (outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i + j)
      have hit : (outputRegion c.cpu).Contains p := caller_region_contains_offset (outputRegion c.cpu)
        c.outputRAM.noWrap _ (by change _ < 128; omega)
      change s.mem.canWrite p 1 = true
      unfold Arm64.Memory.canWrite
      rw [allPerm_eq_of_perm path.permissions]
      exact (restricted_write (oneByte (P := (borrow base c.cpu).exclusive) (.inr hit))).trans
        (c.outputWrite p hit)
  have even := Crypto.Ed25519.PublicKey.RISCV64.forwardEven base 254 (by have := c.aligned; omega) (by decide)
  exact segment (start := 95) (count := 33) outputCode (c.wrapper.native path)
    pc (pc.symm ▸ even) (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (c.permissions.preserved path.permissions) grant

end Crypto.Ed25519.PointMul.RISCV64

