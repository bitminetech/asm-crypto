import Proofs.SHA512Update.X86Caller
import Proofs.SHA512Blocks.X86OrdinaryTailLoop

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess RepairedUpdatePath TailCopyView TailCopyInput
  tailCopyPrefix_effect tailCopyStart tailCopied OrdinaryTailLoop TailCopyPlacement)
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset DataAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants fragmentDataGrants_fromObservations)

private theorem noCopyRemainder {s : Cpu} {n : Nat} {j : Nat} (setup : TailCopyInput s n)
    (before : TailCopyView s (seedCopyPrefix s j) n j) (used : j < n) :
    (seedCopyPrefix s j).regs.get .rcx ≠ 0#64 := by
  intro none
  have equal : BitVec.ofNat 64 n = BitVec.ofNat 64 j := by
    have sub := before.left.symm.trans none
    simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp sub
  have values := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat] at values
  have bound := setup.bounded
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tail_loop_from_site {base : Val} {rights : Authority} {before : Cpu} {len : Nat}
    (setup : TailCopyInput (tailCopyStart before) len)
    (args : RepairedUpdateAccess base rights before updateCopyArgsCode)
    (text : loaded update base before) (rules : CodeAuthority update base rights)
    (startPC : (tailCopyStart before).rip = base + 189#64)
    (srcByte : ∀ j < len, canonical ((tailCopyStart before).regs.get .rbp + BitVec.ofNat 64 j) = true ∧
      rights.readable ((tailCopyStart before).regs.get .rbp + BitVec.ofNat 64 j))
    (outByte : ∀ j < len, canonical ((tailCopyStart before).regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      rights.writable ((tailCopyStart before).regs.get .rdi + BitVec.ofNat 64 j)) :
    OrdinaryTailLoop base rights before len := by
  let begin := before
  let start := tailCopyStart begin
  have codeStart : loaded update base start := fragment_keepsOtherText args rules text
  have guard (k : Nat) (fits : k ≤ len) (loadedBefore : loaded update (base) (seedCopyPrefix start k)) :
      RepairedUpdateAccess (base) rights (seedCopyPrefix start k) updateCopyTest := by
    let before := seedCopyPrefix start k
    have cursor := tailCopyPrefix_effect start setup k fits
    have tested := copyTest_effect before cursor.live (by rw [show before.rip = _ from cursor.pc]; exact setup.exit)
    have atPC : before.rip = base + 189#64 := by
      rw [show before.rip = _ from cursor.pc, show start.rip = _ from startPC]
    have none : observedDataGrants rights updateCopyTest before :=
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    exact fragmentPlacement_fromText (show checkedFragment seedDecode update 189 updateCopyTest = true by decide +kernel)
      atPC loadedBefore rules none tested.live
  have loop (k : Nat) (fits : k ≤ len) :
      RepairedUpdatePath (base) rights start (seedCopyPrefix start k) ∧
        loaded update (base) (seedCopyPrefix start k) ∧
        (∀ i < k, RepairedUpdateAccess (base) rights (copyTested (seedCopyPrefix start i)) updateCopyData) ∧
        (∀ i < k, RepairedUpdateAccess (base) rights (copyDataMoved (seedCopyPrefix start i)) [updateCopyJump]) := by
    induction k with
    | zero => exact ⟨⟨[], [], .nil _⟩, codeStart, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      let before := seedCopyPrefix start k
      let testing := copyTested before
      let copied := copyDataMoved before
      have q := ih (by omega)
      have cursor := tailCopyPrefix_effect start setup k (by omega)
      have tested := copyTest_effect before cursor.live (by rw [show before.rip = _ from cursor.pc]; exact setup.exit)
      have guardCode := guard k (by omega) q.2.1
      have testedText := fragment_keepsOtherText guardCode rules q.2.1
      have more := noCopyRemainder setup cursor (by omega)
      have atData : testing.rip = base + 194#64 := by
        rw [show testing.rip = _ from tested.pc, if_neg more, show before.rip = _ from cursor.pc,
          show start.rip = _ from startPC, BitVec.add_assoc]
        rfl
      have addresses : testing.regs.get .rbp = start.regs.get .rbp + BitVec.ofNat 64 k ∧
          testing.regs.get .rdi = start.regs.get .rdi + BitVec.ofNat 64 k :=
        ⟨(congrArg (·.get .rbp) tested.registers).trans cursor.source,
          (congrArg (·.get .rdi) tested.registers).trans cursor.dest⟩
      have grant : observedDataGrants rights updateCopyData testing := by
        apply fragmentDataGrants_fromObservations
        · intro i member u
          simp only [updateCopyData, List.mem_cons, List.mem_nil_iff, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro e present a member p place
          have used : a ∈ (blockObservation updateCopyData testing).flatMap (fun event => event.2.2) := List.mem_flatMap.mpr ⟨e, present, member⟩
          rw [updateCopy_observed testing tested.live] at used
          change a ∈ [⟨false, testing.regs.get .rbp, 1⟩, ⟨true, testing.regs.get .rdi, 1⟩] at used
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
          rcases used with rfl | rfl
          · obtain ⟨j, small, eq⟩ := place
            change j < 1 at small
            have zero : j = 0 := by omega
            rw [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at eq
            subst p
            rw [addresses.1]
            exact srcByte k (by omega)
          · obtain ⟨j, small, eq⟩ := place
            change j < 1 at small
            have zero : j = 0 := by omega
            rw [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at eq
            subst p
            rw [addresses.2]
            exact outByte k (by omega)
      have moved := updateCopy_effect testing tested.live
      have dataCode := fragmentPlacement_fromText
        (show checkedFragment seedDecode update 194 updateCopyData = true by decide +kernel) atData testedText rules grant moved.live
      have copiedText := fragment_keepsOtherText dataCode rules testedText
      have atJump : copied.rip = base + 209#64 := by
        rw [show copied.rip = _ from moved.pc, atData, BitVec.add_assoc]
        rfl
      have done := copyIteration_effect before cursor.live more
        (by rw [show before.rip = _ from cursor.pc]; exact setup.code)
        (by rw [show before.rip = _ from cursor.pc]; exact setup.exit)
      have jumpCode : RepairedUpdateAccess (base) rights copied [updateCopyJump] :=
        fragmentPlacement_fromText (show checkedFragment seedDecode update 209 [updateCopyJump] = true by decide +kernel)
          atJump copiedText rules ⟨⟨[], rfl, by simp⟩, trivial⟩ done.live
      refine ⟨q.1.trans ((MachineSeedPath.fragment guardCode).trans ((MachineSeedPath.fragment dataCode).trans
        (MachineSeedPath.fragment jumpCode))), fragment_keepsOtherText jumpCode rules copiedText, ?_, ?_⟩
      · intro j fits
        by_cases same : j = k
        · subst j
          exact dataCode
        · exact q.2.2.1 j (by omega)
      · intro j fits
        by_cases same : j = k
        · subst j
          exact jumpCode
        · exact q.2.2.2 j (by omega)
  have cursor := tailCopyPrefix_effect start setup len (Nat.le_refl _)
  have last := copyTest_effect (seedCopyPrefix start len) cursor.live (by rw [cursor.pc]; exact setup.exit)
  have along := loop len (Nat.le_refl _)
  have ending := guard len (Nat.le_refl _) along.2.1
  have donePC : (tailCopied begin len).rip = base + 211#64 := by
    have zero : (seedCopyPrefix start len).regs.get .rcx = 0#64 :=
      cursor.left.trans (BitVec.sub_self _)
    change (copyTested (seedCopyPrefix start len)).rip = _
    rw [last.pc, if_pos zero, cursor.pc, show start.rip = _ from startPC, BitVec.add_assoc]
    rfl
  exact ⟨(MachineSeedPath.fragment args).trans (along.1.trans (MachineSeedPath.fragment ending)),
    fragment_keepsOtherText ending rules along.2.1, donePC, last.live,
    ⟨fun k fit => guard k fit (loop k fit).2.1, along.2.2.1, along.2.2.2⟩⟩

end Crypto.SHA512Update.X86_64
