import Proofs.BlsFp2Sgn0.RISCVSchedule

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Keccak256 (DecodedBytes)
open Crypto.Poly1305.RISCV64 (loaded)
open LeanRV64D (instruction)

def flagOp : ExtendedOp := .setIfZero 20#5 5#5

def flagEvents (s : CPU) : List (List Access) := [[.fetch s.pc 4]]

private def site : DecodedBytes Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.Op.width flagBytes 0 0 flagOp :=
  ⟨[], riscvInstructions[29]!, [], rfl, rfl, by decide +kernel, by decide +kernel⟩

private theorem flag_ast (ast : instruction) (projected : aesInstruction (4, ast) = some flagOp) :
    ast = .ITYPE (1#12, .Regidx 5#5, .Regidx 20#5, .SLTIU) := by
  unfold aesInstruction at projected
  split at projected
  · cases projected
  · rename_i _ src dst same
    change ast = _ at same
    subst ast
    cases src with
    | Regidx src =>
      cases dst with
      | Regidx dst =>
        change some (Crypto.AES128CTR.RISCV64.Op.setIfZero dst src) = some flagOp at projected
        unfold flagOp at projected
        cases projected
        rfl
  · cases projected
  · cases projected
  · obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp projected
    cases impossible

private theorem certificate (m : Machine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk flagBytes m 0 := by
  have h := wrapper_certificate m profile (i := 29) (by decide +kernel)
  exact h

theorem flag_allowed {base : Addr} (c : Invocation base) {serial : CPU}
    (pc : serial.pc = (Image.flag).address base) : Allowed (scope base c.cpu) (flagEvents serial) := by
  intro events occurred access found
  obtain rfl := List.mem_singleton.mp occurred
  obtain rfl := List.mem_singleton.mp found
  refine ⟨?_, fun _ impossible => impossible.elim, fun _ impossible => impossible.elim,
    fun _ impossible => impossible.elim⟩
  rintro _ ⟨j, fits, rfl⟩
  change j < 4 at fits
  rw [pc]
  exact c.image_held .flag j (by rw [show (Image.flag).bytes = flagBytes from rfl, flag_extent]; omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem schedule_flag {base : Addr} {c : Invocation base} {env : c.Environment}
    {serial actual : CPU} {m : Machine} (start : ScheduleState env serial actual m)
    (pc : serial.pc = Image.flag.address base) (tick : Nat) :
    ∃ out next, SailRun env.schedule tick m actual (flagEvents serial) next out ∧
      ScheduleState env (flagOp.step serial) out next ∧ Allowed (scope base c.cpu) (flagEvents serial) := by
  let live := actual.write (env.schedule.advance tick actual)
  let resumed := resumeRAM m live.mem
  have board : ScalarBoard resumed := (env.board.of_system start.system).replaceRAM _
  have agreement : StateAgrees resumed live := resumeRAM_registers m actual _ start.native.regs
  have atFlag : live.pc = Image.flag.address base := start.agrees.pc.symm.trans pc
  have position : live.pc = Image.flag.address base + BitVec.ofNat 64 0 := by simpa using atFlag
  have permissions := start.code .flag
  have image : loaded flagBytes (Image.flag.address base) live := by
    intro j bound
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (env.schedule.preserves tick actual _ (permissions.held j bound)).symm)).trans
      (permissions.image j bound)
  have placement : ChunkCodePlacement flagBytes (Image.flag.address base) live.mem :=
    ⟨permissions.place.window, permissions.executable tick actual permissions.place.executable, permissions.place.packed⟩
  obtain ⟨packed, physical⟩ := placement.site_fetch site position (atFlag ▸ c.imageAlign .flag)
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site image position packed
    (certificate resumed board.decode)
  have exactAst : ast = .ITYPE (1#12, .Regidx 5#5, .Regidx 20#5, .SLTIU) := flag_ast ast projected
  obtain ⟨next, retired, related, stable⟩ := exactAst ▸ aes_seqz_retires resumed live agreement 20#5 5#5
  have stepped := stepScalar_of_fetch (board.fetch agreement.regs.pc agreement.ram physical) decoded board.compressed retired
  have traced : flagOp.accesses live = [.fetch serial.pc 4] := by
    change [Access.fetch live.pc 4] = _
    rw [show live.pc = serial.pc from start.agrees.pc.symm]
  have schedule : SailRun env.schedule tick m actual (flagEvents serial) next (flagOp.step live) := by
    rw [flagEvents, ← traced]
    exact OpSchedule.cons (op := flagOp) decoded projected stepped (.nil _ _ _)
  have same : BorrowAgreement (scope base c.cpu).protected serial live :=
    start.agrees.trans ⟨rfl, rfl, fun p held => env.schedule.preserves tick actual p held⟩
  have after := flagOp.step_agrees same (fun a h => by
    obtain rfl := List.mem_singleton.mp (show a ∈ [Access.fetch serial.pc 4] from h)
    have allowed := flag_allowed c pc
    exact Crypto.HMACSHA256.RISCV64.within_scope (allowed [Access.fetch serial.pc 4] (List.mem_singleton_self _)
      (Access.fetch serial.pc 4) (List.mem_singleton_self _)))
  have code : ScheduledCodeFrame env.schedule tick actual (flagOp.step live) :=
    .step (by intro p; rfl) (by intro p executable; rfl) (.nil _ _)
  exact ⟨_, next, schedule, ⟨after, related, start.system.trans stable, fun i => code.keep (start.code i),
    start.permissions⟩, flag_allowed c pc⟩

end Crypto.BlsFp2Sgn0.RISCV64
