import Proofs.KzgCellChallenge.RISCVPayload

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute loaded CodeGrants Replay fragment_replay)

def payloadArgs (proof : Bool) : List Op := if proof then proofArgs else cellArgs
def payloadSetupOffset (proof : Bool) : Nat := if proof then 492 else 460
def payloadCopyOffset (proof : Bool) : Nat := if proof then 510 else 476
def payloadNextOffset (proof : Bool) : Nat := if proof then 526 else 492

def payloadStart (proof : Bool) (s : CPU) : CPU := execute (payloadArgs proof) s
def payloadFinished (proof : Bool) (s : CPU) : CPU := copies (payloadStart proof s) (payloadWords proof)

structure PayloadPathResult {image : Image} {base : Addr} (c : Invocation image base)
    (s : CPU) (i : Fin c.args.entries.size) (proof : Bool) : Prop where
  view : MemoryView c (payloadFinished proof s).mem
  pc : (payloadFinished proof s).pc = base + BitVec.ofNat 64 (payloadNextOffset proof)
  dest : (payloadFinished proof s).reg 22#5 =
    c.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset c.args i.val + if proof then 2112 else 2064)
  register : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 14#5 → r ≠ 15#5 → r ≠ 22#5 →
    (payloadFinished proof s).reg r = s.reg r
  bytes : ByteSpan (payloadFinished proof s).mem
    (c.cpu.reg 12#5 + BitVec.ofNat 64 (payloadOffset c.args i.val proof)) (payloadBytes i proof)
  outside : ∀ p, ¬(Crypto.HMACSHA256.regionSlice (c.args.work (c.cpu.reg 12#5))
    (payloadOffset c.args i.val proof) (payloadStride proof)).Contains p →
    (payloadFinished proof s).mem.cells p = s.mem.cells p

theorem payload_path {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 18#5 = c.request.base)
    (i : Fin c.args.entries.size) (index : s.reg 23#5 = BitVec.ofNat 64 i.val) (proof : Bool)
    (cursor : s.reg 22#5 = c.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset c.args i.val + if proof then 2064 else 0))
    (pc : s.pc = base + BitVec.ofNat 64 (payloadSetupOffset proof))
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s) :
    ∃ events, Replay image.chunks base s (payloadArgs proof ++ copyRounds (payloadWords proof)) events
      (payloadFinished proof s) ∧ PayloadPathResult c s i proof := by
  let start := payloadStart proof s
  let words := payloadWords proof
  let out := payloadFinished proof s
  have ready := payload_ready view request i index proof cursor
  have text := exact_arguments image
  have checked : Crypto.Poly1305.RISCV64.checkFragment image.chunks (payloadSetupOffset proof)
      (payloadArgs proof) = true := by
    cases proof
    · exact text.2.2.2.1
    · exact text.2.2.2.2.1
  obtain ⟨argsEvents, argsRun⟩ := fragment_replay checked pc code exec ready.1
  obtain ⟨copyCode, copyExec⟩ := argsRun.keeps_code code exec
  have entered : start.pc = base + BitVec.ofNat 64 (payloadCopyOffset proof) := by
    cases proof
    · change (execute cellArgs s).pc = _
      rw [(cell_arguments s).1, pc, BitVec.add_assoc]
      rfl
    · change (execute proofArgs s).pc = _
      rw [(proof_arguments s).1, pc, BitVec.add_assoc]
      rfl
  have source : start.reg 14#5 = _ := ready.2.1
  have dest : start.reg 22#5 = c.cpu.reg 12#5 + BitVec.ofNat 64 (payloadOffset c.args i.val proof) :=
    ready.2.2.1
  have before : start.mem = s.mem := ready.2.2.2.2
  have copied := payload_effect (before.symm ▸ view) i proof source dest ready.2.2.2.1
  have positive : 0 < words := by cases proof <;> decide
  have bound : 8 * words < 2 ^ 64 := by cases proof <;> decide
  have site : payloadCopyOffset proof ∈ copyStarts := by cases proof <;> decide
  obtain ⟨copyEvents, runCopy⟩ :=
    copy_replayed site entered copyCode copyExec words positive bound copied.count copied.grants words (Nat.le_refl _)
  have progress := copy_prefix start words words positive bound (Nat.le_refl _) copied.count copied.grants.separate
  refine ⟨argsEvents ++ copyEvents, argsRun.append runCopy, copied.view, ?_, ?_, ?_, copied.bytes, ?_⟩
  · have moved : out.pc = start.pc + 16#64 := by
      simpa only [if_pos rfl] using progress.pc
    rw [moved, entered, BitVec.add_assoc]
    cases proof <;> rfl
  · have moved : out.reg 22#5 = start.reg 22#5 + BitVec.ofNat 64 (8 * words) := progress.dest
    rw [moved, dest, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases proof <;> rfl
  · intro r h5 h6 h14 h15 h22
    have keep : ∀ (p : Bool) (r : Reg), r ≠ 5#5 → r ≠ 6#5 → r ≠ 14#5 → r ≠ 15#5 → r ≠ 22#5 →
        (payloadArgs p).all (fun op => !(op.target == some r)) = true := by decide +kernel
    exact (progress.preserved r h5 h22 h14 h15).trans
      (execute_keeps_register _ s r (keep proof r h5 h6 h14 h15 h22))
  · intro p away
    exact (copied.outside p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) before)

end Crypto.Kzg.CellChallenge.RISCV64
