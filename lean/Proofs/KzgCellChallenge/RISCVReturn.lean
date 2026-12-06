import Proofs.KzgCellChallenge.RISCVFrame
import Proofs.Poly1305.RISCV64Replay

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op Replay execute observations loaded CodeGrants DataGrants checkFragment fragment_replay)
open Crypto.HMACSHA256.RISCV64 (restoredFrame returnCode)

theorem epilogue_ready (s : CPU) (aligned : (s.reg 2#5).toNat % 8 = 0)
    (safe : s.mem.canRead (s.reg 2#5) 112 = true) :
    DataGrants ((returnCode .key).map fun i => Op.core (.core i)) s := by
  apply Crypto.Kzg.Challenge.RISCV64.data_grants
  rw [Crypto.Kzg.Challenge.RISCV64.occurrences_lift, Crypto.HMACSHA256.RISCV64.return_events]
  intro event present a member kind
  simp only [Crypto.HMACSHA256.RISCV64.epilogueEvents, Crypto.HMACSHA256.RISCV64.spillEvents,
    Crypto.HMACSHA256.RISCV64.frameSlots, Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
  all_goals try solve | change false = true at kind; contradiction
  all_goals
    simp only [if_neg False.elim, Nat.zero_add]
    apply Crypto.HMACSHA256.RISCV64.read_of_grant aligned _ _ safe <;> decide

private theorem fixed_wrapper_ops (image : Image) :
    image.chunks.all (fun chunk =>
      ((Crypto.Poly1305.RISCV64.decodeChunk chunk).map fun op =>
        op.target != some 3#5 && op.target != some 4#5).getD false) = true := by
  cases image <;> decide +kernel

theorem wrapper_fixed {image : Image} {base : Addr} {s out : CPU} {ops : List Op} {seen : List (List Access)}
    (ran : Replay image.chunks base s ops seen out) (code : loaded image.chunks base s)
    (text : CodeGrants image.chunks base s) (r : Reg) (fixed : r = 3#5 ∨ r = 4#5) :
    out.reg r = s.reg r := by
  induction ran with
  | nil => rfl
  | @step s out op ops events fetched grants rest ih =>
    let off := (s.pc - base).toNat
    have pc : s.pc = base + BitVec.ofNat 64 off := (Crypto.ARM64.Imported.address_reconstruct _ _).symm
    have atSite : Crypto.Poly1305.RISCV64.decodeAt image.chunks off = some op := by
      cases h : Crypto.Poly1305.RISCV64.decodeAt image.chunks off with
      | none =>
        change (Crypto.Poly1305.RISCV64.decodeAt image.chunks off).bind
          (fun expected => Crypto.Poly1305.RISCV64.decodeChunk
            (Crypto.Keccak256.fetchBytes (fun a => UInt8.ofBitVec (s.mem.read8 a)) s.pc expected.width)) =
              some op at fetched
        rw [h] at fetched
        cases fetched
      | some expect =>
        have exactFetch := Crypto.Poly1305.RISCV64.fetch_loaded code pc (s.pc - base).isLt h
        rw [fetched] at exactFetch
        rw [← Option.some.inj exactFetch]
    obtain ⟨site⟩ := Crypto.Poly1305.RISCV64.sail_parsed_site atSite
    have member : site.bytes ∈ image.chunks :=
      (congrArg (fun bytes => site.bytes ∈ bytes) site.partition).mpr (by simp)
    have check := List.all_eq_true.mp (fixed_wrapper_ops image) site.bytes member
    rw [site.decoded] at check
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, bne_iff_ne] at check
    have kept : op.target ≠ some r := by rcases fixed with rfl | rfl; exact check.1; exact check.2
    exact (ih (Crypto.Poly1305.RISCV64.loaded_after_instruction code text grants) (text.keep op)).trans
      (op.keeps_register _ _ kept)

def returnOps : List Op := (returnCode .key).map fun i => Op.core (.core i)

theorem exact_return (image : Image) : checkFragment image.chunks 546 returnOps = true := by
  cases image <;> decide +kernel

theorem return_effect (s : CPU) : execute returnOps s = restoredFrame .key s := by
  let lift := fun (ops : List Crypto.HMACSHA256.RISCV64.Op) => ops.map fun op => Op.core (.core op)
  have run (ops : List Crypto.HMACSHA256.RISCV64.Op) (t : CPU) :
      execute (lift ops) t = Crypto.HMACSHA256.RISCV64.runOps ops t := by
    induction ops generalizing t with
    | nil => rfl
    | cons op rest ih =>
      change execute (lift rest) (op.step t) = _
      rw [ih]
      rfl
  have native := Crypto.HMACSHA256.RISCV64.return_frame .key s
  rw [Crypto.HMACSHA256.RISCV64.runRange, Crypto.HMACSHA256.RISCV64.returned_decoded, Option.map_some] at native
  exact (run _ s).trans (Option.some.inj native)

theorem return_path {image : Image} {base : Addr} {s : CPU} (pc : s.pc = base + 546#64)
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s)
    (aligned : (s.reg 2#5).toNat % 8 = 0) (safe : s.mem.canRead (s.reg 2#5) 112 = true) :
    ∃ events, Replay image.chunks base s returnOps events (restoredFrame .key s) := by
  obtain ⟨events, run⟩ := fragment_replay (exact_return image) pc code exec (epilogue_ready s aligned safe)
  exact ⟨events, return_effect s ▸ run⟩

end Crypto.Kzg.CellChallenge.RISCV64
