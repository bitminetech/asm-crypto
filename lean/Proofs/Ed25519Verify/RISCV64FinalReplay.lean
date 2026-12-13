import Proofs.Ed25519Verify.RISCV64FinalBlocks
import Proofs.Ed25519Verify.RISCV64Cursor

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open LeanRV64D LeanRV64D.Functions
open private run_decode_register run_decode_mul_op run_currentlyEnabled_pause from Models.RISCV64SailDecodeProof
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op execute dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace BorrowedInstruction observePolyCode
  NativeOp nativeInstruction decodeNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (memoryEvent)

inductive LocalBlock | zero | copyX | copyT | compare | flag | rejectScalar

def LocalBlock.code : LocalBlock → List Op
  | .zero => zeroCode
  | .copyX => copyFieldCode 256
  | .copyT => copyFieldCode 352
  | .compare => comparePrefix
  | .flag => flagCode
  | .rejectScalar => scalarRejectCode

def LocalBlock.index : LocalBlock → Nat
  | .zero => 76
  | .copyX => 85
  | .copyT => 97
  | .compare => 112
  | .flag => 130
  | .rejectScalar => 133

def LocalBlock.offset (block : LocalBlock) : Nat := byteLength (leading block.index)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem local_replay {scope : BorrowScope} {base : Addr} {s : CPU} (block : LocalBlock)
    (text : CallerText image base extent s)
    (pc : s.pc = base + BitVec.ofNat 64 block.offset)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (grants : ∀ a ∈ dataEvents block.code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode block.code s) (execute block.code s) := by
  apply segment (start := block.index) (count := block.code.length) block.code text pc even
  · cases block <;> decide +kernel
  · cases block <;> unfold ChunkPacked <;> decide +kernel
  · cases block <;> decide +kernel
  · cases block <;> decide +kernel
  · cases block <;> decide +kernel
  · exact permissions
  · exact grants

private def setChunk := image[129]!
private def setByte (i : Nat) := setChunk[i]!.toBitVec

private theorem setDecode (m : Machine) (profile : DecodeProfile m) :
    ∃ ast, decodeResult m setByte 0 setChunk.size = some (setEqual.width, .ok ast m) ∧
      nativeInstruction (setEqual.width, ast) = some setEqual := by
  obtain ⟨width, ast, op, parsed, project, legacy⟩ := sail_decode m profile 129 (by decide +kernel)
  have same : decodeNative setChunk = some setEqual := by decide +kernel
  change decodeNative setChunk = some op at legacy
  have opc := Option.some.inj (legacy.symm.trans same)
  subst op
  have w : width = 4 := by
    change some (4, (encdec_backwards 0x00133313#32).run m) = _ at parsed
    exact (Prod.mk.inj (Option.some.inj parsed)).1.symm
  exact ⟨ast, by simpa only [w] using parsed, by simpa only [w] using project⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem seqz_placement {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 404#64)
    (even : s.pc.toNat % 2 = 0) (rights : ScopedPermissions scope s.mem) :
    FetchPlacement s.mem s.pc ∧ (∀ i < setChunk.size, s.mem.read8 (s.pc + BitVec.ofNat 64 i) = setByte i) := by
  have execute : s.mem.canExec s.pc 4 = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    have off : 404 + j < extent := by
      have size : extent = 492 := by decide +kernel
      omega
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp text.exec (404 + j) off
  have fetch : FetchPlacement s.mem s.pc := ⟨even, pc ▸ text.ram.offset (k := 404) (by decide +kernel) (by decide), execute⟩
  have code (i : Nat) (fit : i < 4) : scope.protected (s.pc + BitVec.ofNat 64 i) :=
    rights.exec _ ((allPerm_true_iff _ _ _ _).mp execute i fit)
  have loaded : ∀ i < setChunk.size, s.mem.read8 (s.pc + BitVec.ofNat 64 i) = setByte i := by
    intro i fit
    have small : i < 4 := fit
    interval_cases i <;>
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] <;>
      exact congrArg UInt8.toBitVec (text.loaded _ (by decide +kernel))
  exact ⟨fetch, loaded⟩

open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem seqz_run {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 404#64)
    (held : ∀ i < 4, scope.protected (s.pc + BitVec.ofNat 64 i))
    (even : s.pc.toNat % 2 = 0)
    (env : Environment scope) (tick : Nat) (m : Machine)
    (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s [[.fetch s.pc 4]] next out ∧
      out.pc = (setEqual.step s).pc ∧ out.regs = (setEqual.step s).regs ∧
      ∀ p, scope.protected p → out.mem.cells p = s.mem.cells p := by
  let cur := s.write (env.schedule.advance tick s)
  let resumed := resumeRAM m cur.mem
  have rboard : ScalarBoard resumed := board.replaceRAM _
  have rstate : StateAgrees resumed cur := resumeRAM_registers m s _ state.regs
  have same {j : Nat} (fit : j < 4) : cur.mem.cells (s.pc + BitVec.ofNat 64 j) =
      s.mem.cells (s.pc + BitVec.ofNat 64 j) :=
    (env.schedule.preserves tick s _ (held j fit)).symm
  have fetch0 : FetchPlacement s.mem s.pc := by
    refine ⟨even, pc ▸ text.ram.offset (k := 404) (by decide +kernel) (by decide), ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i fit
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp text.exec (404 + i) (by
      have size : extent = 492 := by decide +kernel
      omega)
  have fetch : FetchPlacement cur.mem cur.pc := by
    refine ⟨even, fetch0.2.1, ?_⟩
    exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (fun i hi => same hi)).trans fetch0.2.2
  have bytes : ∀ i < setChunk.size, cur.mem.read8 (cur.pc + BitVec.ofNat 64 i) = setByte i := by
    intro i fit
    have smaller : i < 4 := fit
    change cur.mem.read8 (s.pc + BitVec.ofNat 64 i) = _
    rw [read8_of_cell _ (same smaller), pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases i <;> exact congrArg UInt8.toBitVec (text.loaded _ (by decide +kernel))
  have decodedInput : ∀ mm : Machine, DecodeProfile mm →
      decodeResult mm setByte 0 4 = some (4, .ok (.ITYPE (1#12, .Regidx 6, .Regidx 6, .SLTIU)) mm) := by
    intro mm profile
    change some (4, (encdec_backwards 0x00133313#32).run mm) = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_decode_register,
      encdec_iop_backwards, show Sail.BitVec.extractLsb (1258259#32) 14 12 = 3#3 from rfl, run_decode_mul_op, run_currentlyEnabled_pause, run_currentlyEnabled_zicfilp mm profile.privilege profile.security,
      run_currentlyEnabled_mul mm profile.misa, run_currentlyEnabled_zmmul mm profile.misa, if_false, if_true]
    rfl
  let ast : instruction := .ITYPE (1#12, .Regidx 6, .Regidx 6, .SLTIU)
  have decoded := decodeFetched_of_chunk (chunk := setChunk) bytes (decodedInput resumed rboard.decode)
  obtain ⟨next, retired, agrees, stable⟩ := aes_seqz_retires resumed cur rstate 6 6
  have moved := stepScalar_of_fetch (rboard.fetch rstate.regs.pc rstate.ram fetch)
    decoded rboard.compressed retired
  have ran : Run env tick m s [[.fetch s.pc 4]] next (setEqual.step cur) :=
    OpSchedule.cons (op := setEqual) (ast := ast) decoded (by decide) moved (.nil _ _ _)
  refine ⟨next, setEqual.step cur, ⟨ran, agrees, stable, ?_⟩, rfl, rfl, ?_⟩
  · intro e he a ha
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨fun p hit => by
      obtain ⟨i, fit, addr⟩ := hit
      exact addr ▸ held i fit, by simp [memoryEvent], by simp [memoryEvent]⟩
  · exact fun p hp => (env.schedule.preserves tick s p hp).symm

end Crypto.Ed25519.Verify.RISCV64
