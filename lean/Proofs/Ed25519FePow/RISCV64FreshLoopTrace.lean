import Proofs.Ed25519FePow.RISCV64FreshFetch

namespace Crypto.Ed25519.FePow.RISCV64
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace forwardEven observePolyCode)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (bv_add_sub_add_left)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def probeLoadCode : List Op :=
  [scalar (.srli 5 9 6#6) 4, scalar (.slli 5 5 3#6) 2, scalar (.add 5 5 18) 2,
    scalar (.load .double 5 5 0#64) 4]

def probeTailCode : List Op := [scalar (.andi 5 5 1#64) 4, scalar (.branch .eq 5 0 16#64) 4]
def decrementCode : List Op := [scalar (.addi 9 9 (-1#64)) 2]
def joinCode : List Op := [scalar (.jump 18#64) 2]

def probeLoaded (s : CPU) := execute probeLoadCode s
def probeShifted (s : CPU) := shiftOp.step (probeLoaded s)
def decremented (s : CPU) := execute decrementCode s

def probeAddress (s : CPU) := ((s.reg 9#5 >>> 6) <<< 3) + s.reg 18#5

theorem probeLoad_data (s : CPU) : dataEvents probeLoadCode s = [.read (probeAddress s) .double] := by
  simp (config := {decide := true}) [probeLoadCode, probeAddress, dataEvents, Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

theorem probeLoad_observations (s : CPU) :
    observePolyCode probeLoadCode s =
      [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 2], [.fetch (s.pc + 6#64) 2],
        [.fetch (s.pc + 8#64) 4, .read (probeAddress s) .double]] := by
  simp (config := {decide := true}) [observePolyCode, probeLoadCode, probeAddress, Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, BitVec.add_assoc]

private theorem probeLoad_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (within : n < (codeWindow 34 4).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (codeWindow 34 4) m n := by
  change n < 4 at within
  cases n with
  | zero => sail_decode32 (0x0064d293#32) in m under profile as polyInstruction
      agrees (decodeChunk (codeWindow 34 4)[0]!)
  | succ n =>
    cases n with
    | zero => sail_decode16 (0x028e#16) in m under profile as polyInstruction
        agrees (decodeChunk (codeWindow 34 4)[1]!)
    | succ n =>
      cases n with
      | zero => sail_decode16 (0x92ca#16) in m under profile as polyInstruction
          agrees (decodeChunk (codeWindow 34 4)[2]!)
      | succ n =>
        have eq : n = 0 := by omega
        subst n
        sail_decode32 (0x0002b283#32) in m under profile as polyInstruction
          agrees (decodeChunk (codeWindow 34 4)[3]!)

private theorem probeTail_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (within : n < (codeWindow 39 2).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (codeWindow 39 2) m n := by
  change n < 2 at within
  cases n with
  | zero => sail_decode32 (0x0012f293#32) in m under profile as polyInstruction
      agrees (decodeChunk (codeWindow 39 2)[0]!)
  | succ n =>
    have eq : n = 0 := by omega
    subst n
    sail_decode32 (0x00028863#32) in m under profile as polyInstruction
      agrees (decodeChunk (codeWindow 39 2)[1]!)

private theorem decrement_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (within : n < (codeWindow 54 1).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (codeWindow 54 1) m n := by
  have eq : n = 0 := by change n < 1 at within; omega
  subst n
  sail_decode16 (0x14fd#16) in m under profile as polyInstruction
    agrees (decodeChunk (codeWindow 54 1)[0]!)

private theorem join_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (within : n < (codeWindow 45 1).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (codeWindow 45 1) m n := by
  have eq : n = 0 := by change n < 1 at within; omega
  subst n
  sail_decode16 (0xa809#16) in m under profile as polyInstruction
    agrees (decodeChunk (codeWindow 45 1)[0]!)

def probeEvents (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 2], [.fetch (s.pc + 6#64) 2],
    [.fetch (s.pc + 8#64) 4, .read (probeAddress s) .double], [.fetch (s.pc + 12#64) 4],
    [.fetch (s.pc + 16#64) 4], [.fetch (s.pc + 20#64) 4]]

theorem probe_trace {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : CallerText instructions base 196 s) (pc : s.pc = base + 80#64)
    (even : base.toNat % 2 = 0) (word : ExponentWordMemory s (probeAddress s))
    (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (probeEvents s) (exponentProbe s) := by
  have grants (a : Access) (seen : a ∈ dataEvents probeLoadCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [probeLoad_data, List.mem_singleton] at seen
    subst a
    refine ⟨?_, word.ram⟩
    change (((probeAddress s).toNat % 8 == 0) && s.mem.canRead (probeAddress s) 8) = true
    rw [word.aligned, word.read]
    rfl
  have head : BorrowedSailTrace scope.protected s (observePolyCode probeLoadCode s) (probeLoaded s) :=
    trace_from_window 34 4 probeLoadCode text even pc (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      grants (by decide +kernel) (by decide +kernel) probeLoad_decode rights
  have hp : (probeLoaded s).pc = s.pc + 12#64 := by
    change s.pc + 4#64 + 2#64 + 2#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have gp : (probeShifted s).pc = s.pc + 16#64 := by
    change (probeLoaded s).pc + 4#64 = _
    rw [hp, BitVec.add_assoc]
    rfl
  have shift := shift_trace (text.native head) (by rw [hp, pc, BitVec.add_assoc]; rfl)
    even (rights.preserved head.permissions)
  have front := head.append shift
  have tail := trace_from_window 39 2 probeTailCode (text.native front) even
    (by change (probeShifted s).pc = _; rw [gp, pc, BitVec.add_assoc]; rfl) (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel)
    probeTail_decode (rights.preserved front.permissions)
  have combined := front.append tail
  have last (x : CPU) : observePolyCode probeTailCode x = [[.fetch x.pc 4], [.fetch (x.pc + 4#64) 4]] := rfl
  simp only [probeLoad_observations, last, hp, show (shiftOp.step (probeLoaded s)).pc = _ from gp,
    BitVec.add_assoc] at combined
  exact combined

theorem latch_trace {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : CallerText instructions base 196 s) (pc : s.pc = base + 132#64)
    (even : base.toNat % 2 = 0) (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 4]] (exponentAdvance s) := by
  have head : BorrowedSailTrace scope.protected s (observePolyCode decrementCode s) (decremented s) :=
    trace_from_window 54 1 decrementCode text even pc (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) decrement_decode rights
  have last := branch_trace (text.native head) (by change s.pc + 2#64 = _; rw [pc, BitVec.add_assoc]; rfl)
    even (rights.preserved head.permissions)
  exact head.append last

theorem join_trace {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : CallerText instructions base 196 s) (pc : s.pc = base + 114#64)
    (even : base.toNat % 2 = 0) (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 2]] (productJoin s) :=
  trace_from_window 45 1 joinCode text even pc (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) join_decode rights

end Crypto.Ed25519.FePow.RISCV64
