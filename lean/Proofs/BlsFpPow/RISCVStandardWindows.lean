import Proofs.BlsFpPow.RISCVStandardFragments

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Memory Access Width)
open Crypto.RISCV64.SailPort (RAMWindow OperandMemory ChunkCodePlacement)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_read caller_region_write allPerm_true_iff)

theorem Window.readable (r : Region) (m : Memory) (info : Window r)
    (grant : ∀ p, r.Contains p → m.canRead p 1 = true) (off : Nat) (aligned : off % 8 = 0)
    (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true ∧
      RAMWindow (r.base + BitVec.ofNat 64 off) 8 := by
  refine ⟨?_, info.ram.offset fits (by decide)⟩
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read m r info.extent grant off 8 fits⟩
  have start := info.aligned
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Window.writable (r : Region) (m : Memory) (info : Window r)
    (grant : ∀ p, r.Contains p → m.canWrite p 1 = true) (off : Nat) (aligned : off % 8 = 0)
    (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true ∧
      RAMWindow (r.base + BitVec.ofNat 64 off) 8 := by
  refine ⟨?_, info.ram.offset fits (by decide)⟩
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write m r info.extent grant off 8 fits⟩
  have start := info.aligned
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Invocation.stackWindow {base : Addr} (c : Invocation base) : Window (fullStack c.cpu) := by
  refine ⟨c.stack_valid, ?_, c.stackRAM⟩
  change (c.cpu.reg 2#5 - 1008#64).toNat % 8 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod,
    ← Nat.mod_mod_of_dvd (c.cpu.reg 2#5).toNat (by decide : 8 ∣ 16), c.stackAligned]
  decide

theorem Op.keeps_read (op : Op) (s : CPU) (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) :
    (op.step s).mem.canRead p n = true := by
  cases op with
  | core i => exact (i.memory_grants s p n).2 allowed
  | shiftNibble => exact allowed
  | branchSigned => simp only [Op.step]; split <;> exact allowed

theorem mem_write_stable {m n : Memory} (permission : ∀ p, m.perm p = n.perm p) (a : Addr) (size : Nat) :
    m.canWrite a size = n.canWrite a size := by
  simp only [Arm64.Memory.canWrite, allPerm_eq_of_perm permission (fun p => p.w && !p.x)]

theorem fetch_permission {base : Addr} {s : CPU} {off size : Nat}
    (placement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (even : base.toNat % 2 = 0) (aligned : off % 2 = 0)
    (fits : off + size ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2) :
    (Access.fetch s.pc size).permitted s.mem = true := by
  rw [pc]
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff s.mem (·.x) _ _).mpr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff s.mem (·.x) _ _).mp placement.executable _ (by omega)

theorem fetch_only {s : CPU} {pc : Addr} {size : Nat}
    (fetch : (Access.fetch pc size).permitted s.mem = true) :
    OperandMemory s [.fetch pc size] := by
  refine ⟨by simp [fetch], ?_⟩
  intro a member data
  obtain rfl := List.mem_singleton.mp member
  cases data

theorem fetch_store {s : CPU} {pc addr : Addr} {size : Nat} {width : Width}
    (fetch : (Access.fetch pc size).permitted s.mem = true)
    (store : (Access.write addr width).permitted s.mem = true)
    (ram : RAMWindow addr width.bytes) :
    OperandMemory s [.fetch pc size, .write addr width] := by
  refine ⟨by simp [fetch, store], ?_⟩
  intro a member data
  rcases List.mem_cons.mp member with rfl | tail
  · cases data
  · obtain rfl := List.mem_singleton.mp tail
    exact ram

theorem fetch_load {s : CPU} {pc addr : Addr} {size : Nat} {width : Width}
    (fetch : (Access.fetch pc size).permitted s.mem = true)
    (load : (Access.read addr width).permitted s.mem = true)
    (ram : RAMWindow addr width.bytes) :
    OperandMemory s [.fetch pc size, .read addr width] := by
  refine ⟨by simp [fetch, load], ?_⟩
  intro a member data
  rcases List.mem_cons.mp member with rfl | tail
  · cases data
  · obtain rfl := List.mem_singleton.mp tail
    exact ram

end Crypto.BlsFpPow.RISCV64.Standard
