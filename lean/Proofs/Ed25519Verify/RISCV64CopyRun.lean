import Proofs.Ed25519Verify.RISCV64LocalRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode BorrowedSailTrace)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Poly1305.RISCV64 (execute execute_append dataEvents Op scalar)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256 (byteLength)

inductive CopyBlock | r | a | x | t

def CopyBlock.copy : CopyBlock → Copy32
  | .r => copyR
  | .a => copyA
  | .x => copyX
  | .t => copyT

def CopyBlock.index : CopyBlock → Nat
  | .r => 43
  | .a => 51
  | .x => 85
  | .t => 97

def CopyBlock.start : CopyBlock → Nat
  | .r => 152
  | .a => 176
  | .x => 286
  | .t => 312

def CopyBlock.code (b : CopyBlock) := b.copy.code 4

def CopyBlock.width : CopyBlock → Addr
  | .r => 24
  | .a => 32
  | .x | .t => 16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem copyData (b : CopyBlock) (s : CPU) :
    dataEvents b.code s = (List.range 4).flatMap (fun i =>
      [.read (b.copy.from s + BitVec.ofNat 64 (8 * i)) .double,
        .write (b.copy.to s + BitVec.ofNat 64 (8 * i)) .double]) := by
  cases b <;>
    simp (config := {decide := true}) [show List.range 4 = [0,1,2,3] by decide, CopyBlock.code,
      CopyBlock.copy, Copy32.code, Copy32.lane, Copy32.from, Copy32.to, copyR, copyA, copyX, copyT,
      dataEvents, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg, BitVec.add_assoc,
      show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] <;> rfl

theorem CopyBlock.span (b : CopyBlock) : byteLength (leading b.index) = b.start := by
  cases b <;> decide +kernel

set_option maxRecDepth 16000 in
theorem copy_replay {scope : BorrowScope} {base : Addr} {s : CPU} (b : CopyBlock)
    (text : CallerText image base extent s) (pc : s.pc = base + BitVec.ofNat 64 b.start)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (grants : ∀ a ∈ dataEvents b.code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode b.code s) (execute b.code s) := by
  apply segment (start := b.index) (count := 8) b.code text
  · rwa [b.span]
  · exact even
  · cases b <;> decide +kernel
  · cases b <;> unfold ChunkPacked <;> decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · exact permissions
  · exact grants

theorem copy_region_view (b : CopyBlock) (scope : BorrowScope) (s : CPU) :
    b.copy.from (view scope s) = b.copy.from s ∧ b.copy.to (view scope s) = b.copy.to s := by
  simp only [Copy32.from, Copy32.to, view_register, and_self]

theorem CopyBlock.advance (b : CopyBlock) (s : CPU) :
    (execute b.code s).pc = s.pc + b.width := by
  cases b <;>
    simp (config := {decide := true}) [CopyBlock.width, CopyBlock.code, CopyBlock.copy, Copy32.code, Copy32.lane,
      copyR, copyA, copyX, copyT, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write,
      BitVec.add_assoc]

set_option maxRecDepth 16000 in
theorem copy_run {scope : BorrowScope} {base : Addr} {s : CPU} (b : CopyBlock)
    (text : CallerText image base extent s)
    (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + BitVec.ofNat 64 b.start) (even : base.toNat % 2 = 0)
    (source : ReadArea scope s ⟨b.copy.from s, 32⟩)
    (output : WriteArea scope s ⟨b.copy.to s, 32⟩)
    (srcAlign : (b.copy.from s).toNat % 8 = 0) (dstAlign : (b.copy.to s).toNat % 8 = 0)
    (apart : (⟨b.copy.to s, 32⟩ : Region).Disjoint ⟨b.copy.from s, 32⟩)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode b.code s) next out ∧
      out.pc = s.pc + b.width ∧
      (∀ r : Reg, r ≠ 5#5 → out.reg r = s.reg r) ∧
      (∀ p, scope.protected p → out.mem.read8 p = (writeWords s.mem (b.copy.to s) (b.copy.word s) 4).read8 p) := by
  have granted : ∀ a ∈ dataEvents b.code (view scope s), a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    obtain ⟨sAddr, dAddr⟩ := copy_region_view b scope s
    rw [copyData, sAddr, dAddr]
    intro a h
    obtain ⟨i, member, reads⟩ := List.mem_flatMap.mp h
    have fit := List.mem_range.mp member
    have inWord : 8 * i + 8 ≤ 32 := by omega
    have offAlign : (BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by interval_cases i <;> decide
    rcases List.mem_cons.mp reads with rfl | writes
    · exact read_word source (8 * i) inWord (Crypto.Poly1305.RISCV64.aligned_add _ _ srcAlign offAlign)
    · rcases List.mem_singleton.mp writes with rfl
      exact write_word output (8 * i) inWord (Crypto.Poly1305.RISCV64.aligned_add _ _ dstAlign offAlign)
  have path := copy_replay b (clipText text held) pc
    (by rw [show (view scope s).pc = s.pc from rfl, pc]; exact even_add even b.start (by cases b <;> decide))
    (restricted_scope scope s.mem) granted
  obtain ⟨next, out, ran, agree, sys, own, jump, registers, bytes⟩ :=
    replayResolved path env tick m board state
  have holds := b.copy.memory s 4 (by decide) (by cases b <;> decide) (by cases b <;> decide)
    source.ram.noWrap output.ram.noWrap apart
  refine ⟨next, out, ⟨ran, agree, sys, own⟩, jump.trans (b.advance s), ?_, ?_⟩
  · intro r h
    have exactRegister : out.reg r = (execute b.code s).reg r := by simp only [CPU.reg, registers]
    exact exactRegister.trans (b.copy.regKept s 4 r h)
  · intro p h
    exact (bytes p h).trans (congrArg (fun mem : Arm64.Memory => mem.read8 p) holds)

end Crypto.Ed25519.Verify.RISCV64
