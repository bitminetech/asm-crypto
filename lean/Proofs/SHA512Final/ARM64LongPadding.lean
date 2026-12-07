import Proofs.SHA512Final.ARM64Borrow

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees returned)
open Crypto.SHA512Blocks.ARM64.Caller

def afterExtra (s : Arm64.State) (input : Input) := extraReturned s input.count

structure ClearedBuffer (base : Word) (s out : Arm64.State) : Prop where
  path : LinkedPath s out
  pc : out.pc = base + 464#64 + 128#64
  live : out.status = .Running
  text : (final (base + 464#64)).CodeLoaded out.mem

set_option maxRecDepth 8192 in
theorem before_length_replays {base s input} (entry : BorrowEntry base s input)
    (source : TailLoaded s input) :
    ClearedBuffer base s (beforeLength s input.count) ∧
      (112 ≤ input.count.toNat % 128 → ∀ i : Fin 14, (afterExtra s input).mem.canWrite
        ((afterExtra s input).readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true) := by
  have selection := padding_replays entry.toOpeningEntry source
  by_cases short : input.count.toNat % 128 < 112
  · refine ⟨?_, fun long => (Nat.not_le_of_lt short long).elim⟩
    have same : beforeLength s input.count = selected s input := if_pos short
    rw [same]
    exact ⟨selection.path, selection.pc.trans (congrArg ((base + 464#64) + ·) (if_pos short)),
      selection.live, selection.text⟩
  · have long := Nat.le_of_not_gt short
    let chosen := selected s input
    let next := extraEntry chosen
    let output := afterExtra s input
    obtain ⟨site, admitted⟩ := extra_borrow entry source long
    have position := selection.pc.trans (congrArg ((base + 464#64) + ·) (if_neg short))
    have effect := extraEntry_effect chosen position
    have agree : PubliclyAgrees next next := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨_, _, run, _, forms, _⟩ := admitted.publicTrace admitted agree
    have back : LinkedPath s output := site.path.trans (LinkedPath.from run (linkLocal forms))
    have textAtCall : (final (base + 464#64)).CodeLoaded next.mem := effect.memory.symm ▸ selection.text
    have code := keepOtherCode run forms textAtCall
    have live : output.status = .Running := admitted.result.running.trans site.live
    have pc : output.pc = base + 464#64 + 108#64 := admitted.result.returns.trans effect.link
    have buffer : output.readReg64 .x21 = s.readReg64 .x0 + 72#64 :=
      (admitted.result.registers.regs 21 (by decide)).trans
        ((show next.readReg64 .x21 = chosen.readReg64 .x21 from rfl).trans selection.buffer)
    have clear : ∀ i : Fin 14, output.mem.canWrite
        (output.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      obtain ⟨_, path⟩ := back
      intro i
      rw [buffer, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact path.keepsWritable _ _ (caller_region_write s.mem (stateRegion s) entry.stateValid
        entry.stateWrite _ _ (by change 72 + 8 * i.val + 8 ≤ 200; have := i.isLt; omega))
    obtain ⟨rest, finalPC, finalLive⟩ := clearExtra_replays output pc code live clear
    have loaded := rest.keepCode code
    obtain ⟨_, _, loop, loopForms⟩ := rest
    refine ⟨?_, fun _ => clear⟩
    have same : beforeLength s input.count = clearExtraBuffer output := if_neg short
    rw [same]
    exact ⟨back.trans (LinkedPath.from loop (linkLocal loopForms)), finalPC, finalLive, loaded⟩

end Crypto.SHA512Final.ARM64
