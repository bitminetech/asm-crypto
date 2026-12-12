import Proofs.Ed25519PointDecode.ARM64FieldChildren
import Proofs.Ed25519FePow.ARM64FreshPaired

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.FePow.ARM64 (Call SamePublic Routine whole_public serial_result returned finished)

private theorem fetchMem_decode {image : Program} {s : State} {op : Instr}
    (found : image.fetchMem s.mem s.pc = some op) : decode (s.mem.read32 s.pc) = some op := by
  unfold Program.fetchMem at found
  split at found
  · contradiction
  split at found
  · contradiction
  split at found
  · contradiction
  exact found

theorem terminalTrace_unique {Image : Type} {images : Image → Program} {s out other : State}
    {left right : List InstructionObservation}
    (a : LinkedExecution images s left out) (b : LinkedExecution images s right other)
    (terminalA : ∀ tag, (images tag).fetch out.pc = none)
    (terminalB : ∀ tag, (images tag).fetch other.pc = none) : left = right := by
  induction a generalizing right other with
  | nil =>
    cases b with
    | nil => rfl
    | step _ _ declared _ _ => rw [terminalA _] at declared; contradiction
  | step _ _ declared fetched _ ih =>
    cases b with
    | nil => rw [terminalB _] at declared; contradiction
    | step _ _ _ fetched' tail =>
      cases Option.some.inj ((fetchMem_decode fetched).symm.trans (fetchMem_decode fetched'))
      rw [ih tail terminalA terminalB]

private theorem fetchOutside (image : Program) (pc : BitVec 64)
    (past : image.code.length ≤ (pc - image.base).toNat) : image.fetch pc = none := by
  unfold Program.fetch Program.readWordOff
  rw [List.drop_eq_nil_of_le past]
  split <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem powerReturn_noFetch (base : BitVec 64) (tag : Routine) :
    (Crypto.Ed25519.FePow.ARM64.imageAt ((base + BitVec.ofNat 64 powOffset)) tag).fetch (base + 288#64) = none := by
  apply fetchOutside
  cases tag with
  | wrapper =>
    change (Crypto.Ed25519.FePow.ARM64.powerProgram ((base + BitVec.ofNat 64 powOffset))).code.length ≤
      (base + 288#64 - (base + BitVec.ofNat 64 powOffset)).toNat
    rw [show base + 288#64 - (base + BitVec.ofNat 64 powOffset) = (288#64 - 768#64) by
      unfold powOffset; bv_omega]
    change (Crypto.Ed25519.FePow.ARM64.powerProgram 0#64).code.length ≤ _
    decide +kernel
  | multiplier =>
    change (Crypto.Ed25519.FeMul.ARM64.image (((base + BitVec.ofNat 64 powOffset)) + 336#64)).code.length ≤
      (base + 288#64 - (((base + BitVec.ofNat 64 powOffset)) + 336#64)).toNat
    rw [show base + 288#64 - (((base + BitVec.ofNat 64 powOffset)) + 336#64) = (288#64 - 1104#64) by
      unfold powOffset; bv_omega]
    change (Crypto.Ed25519.FeMul.ARM64.image 0#64).code.length ≤ _
    decide +kernel

theorem powerTrace_paired {base : BitVec 64} {a b : Call ((base + BitVec.ofNat 64 powOffset))} {s t : State}
    {left right : List InstructionObservation}
    (runA : LinkedExecution (Crypto.Ed25519.FePow.ARM64.imageAt ((base + BitVec.ofNat 64 powOffset))) a.cpu left s)
    (runB : LinkedExecution (Crypto.Ed25519.FePow.ARM64.imageAt ((base + BitVec.ofNat 64 powOffset))) b.cpu right t)
    (endA : s.pc = base + 288#64) (endB : t.pc = base + 288#64)
    (resume : a.cpu.readReg64 .lr = base + 288#64) (same : SamePublic a b) : left = right := by
  obtain ⟨events, coldA, coldB⟩ := whole_public same
  have haltA (tag : Routine) :
      (Crypto.Ed25519.FePow.ARM64.imageAt ((base + BitVec.ofNat 64 powOffset)) tag).fetch (returned (finished a)).pc = none := by
    rw [(serial_result a).pc, resume]
    exact powerReturn_noFetch base tag
  have haltB (tag : Routine) :
      (Crypto.Ed25519.FePow.ARM64.imageAt ((base + BitVec.ofNat 64 powOffset)) tag).fetch (returned (finished b)).pc = none := by
    rw [(serial_result b).pc, ← same.link, resume]
    exact powerReturn_noFetch base tag
  exact (terminalTrace_unique runA coldA (fun tag => endA.symm ▸ powerReturn_noFetch base tag) haltA).trans
    (terminalTrace_unique runB coldB (fun tag => endB.symm ▸ powerReturn_noFetch base tag) haltB).symm

end Crypto.Ed25519.PointDecode.ARM64
