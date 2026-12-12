import Proofs.KzgFrPow.ARMPublicEntry
import Proofs.KzgFrPow.ARMPublicRound
import Proofs.KzgFrPow.ARMPublicScan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (oneWords)

private theorem roundReady_next {base : Word} {e : ExponentWords} {s : State} {i : Nat}
    (r : RoundReady base e s (i + 1)) (bound : i + 1 < 256) :
    RoundReady base e (iteration e s (i + 1)) i := by
  have first := (iteration_body r.state r.pc bound r.count r.canonical r.inputCanonical).latch bound
  refine ⟨first.state, ?_, first.next (by omega), first.value.symm ▸ updated_canonical _ _ _,
    first.input.symm ▸ r.inputCanonical⟩
  simpa using first.site

def roundsCount (e : ExponentWords) : Nat → Nat
  | 0 => 0
  | i + 1 => roundCount e i + roundsCount e i

theorem rounds_count_bound (e : ExponentWords) (i : Nat) : roundsCount e i ≤ 453 * i := by
  induction i with
  | zero => simp [roundsCount]
  | succ n ih =>
    rw [roundsCount, roundCount]
    split <;> omega

theorem paired_rounds {base : Word} {e : ExponentWords} {s t : State} {i : Nat}
    (a : RoundReady base e s i) (b : RoundReady base e t i) (bounded : i < 256)
    (sp : s.sp = t.sp) (exponent : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ events, events.length = roundsCount e (i + 1) ∧ LinkedExecution (imageAt base) s events (runRounds e i s) ∧
      LinkedExecution (imageAt base) t events (runRounds e i t) := by
  induction i generalizing s t with
  | zero =>
    simpa only [roundsCount, Nat.add_zero] using paired_round (i := ⟨0, by decide⟩) a b sp exponent
  | succ i ih =>
    obtain ⟨observations, bound, beforeS, beforeT⟩ := paired_round (i := ⟨i + 1, bounded⟩) a b sp exponent
    have nextS := (iteration_body a.state a.pc bounded a.count a.canonical a.inputCanonical).latch bounded
    have nextT := (iteration_body b.state b.pc bounded b.count b.canonical b.inputCanonical).latch bounded
    obtain ⟨events, size, afterS, afterT⟩ := ih (roundReady_next a bounded) (roundReady_next b bounded) (by omega)
      (nextS.sp.trans (sp.trans nextT.sp.symm)) (nextS.exponent.trans (exponent.trans nextT.exponent.symm))
    exact ⟨observations ++ events, by rw [List.length_append, bound, size, roundsCount]; rfl, beforeS.append afterS, beforeT.append afterT⟩

private theorem paired_search {base : Word} (a b : Invocation base) (pub : PublicCall a.cpu b.cpu) :
    ∃ events, events.length = scanCount (exponentAt a.cpu) 256 ∧ LinkedExecution (imageAt base) (initialized a.cpu) events (scanned a.cpu) ∧
      LinkedExecution (imageAt base) (initialized b.cpu) events (scanned b.cpu) := by
  have left := initialization_result a.cpu a.initialGrants
  have right := initialization_result b.cpu b.initialGrants
  have ra : ScanReady base (exponentAt a.cpu) (initialized a.cpu) 255 :=
    ⟨left.1.trans (congrArg (· + 0x60#64) a.pc), a.started.code, a.started.exponent, a.started.live, left.2.2.2.1⟩
  have rb : ScanReady base (exponentAt b.cpu) (initialized b.cpu) 255 :=
    ⟨right.1.trans (congrArg (· + 0x60#64) b.pc), b.started.code, b.started.exponent, b.started.live, right.2.2.2.1⟩
  have stack : (initialized a.cpu).sp = (initialized b.cpu).sp :=
    left.2.1.trans ((congrArg (· - 192#64) pub.stack).trans right.2.1.symm)
  have table := left.2.2.2.2.2.1.trans (pub.exponentPointer.trans right.2.2.2.2.2.1.symm)
  obtain ⟨events, bound, first, last⟩ := scan_paired 255 (by decide) ra (pub.exponent.symm ▸ rb) stack table
  have rightRun : LinkedExecution (imageAt base) (initialized b.cpu) events (scanned b.cpu) := by
    unfold scanned
    rw [← pub.exponent]
    exact last
  exact ⟨events, bound, first, rightRun⟩

private theorem scanned_ready {base : Word} (c : Invocation base) (s : Scanned c)
    (more : 0 < significant c.cpu) : RoundReady base (exponentAt c.cpu) (scanned c.cpu) (significant c.cpu - 1) := by
  have accValue : acc (scanned c.cpu) = oneWords.value := congrArg Crypto.P256.ModAdd.Words.value s.accumulator
  have input : original (scanned c.cpu) = inputValue c.cpu := congrArg Crypto.P256.ModAdd.Words.value s.input
  refine ⟨s.state, ?_, s.counter more, accValue.symm ▸ (by decide +kernel : oneWords.value < modulus), input.symm ▸ c.canonical⟩
  simpa only [if_neg (Nat.ne_of_gt more)] using s.site

def mainCount (e : ExponentWords) : Nat := 24 + scanCount e 256 + roundsCount e (rounds e.value 256)

theorem paired_main {base : Word} (a b : Invocation base) (pub : PublicCall a.cpu b.cpu) :
    ∃ events, events.length = mainCount (exponentAt a.cpu) ∧
      LinkedExecution (imageAt base) a.cpu events (bodyEnd a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (bodyEnd b.cpu) := by
  obtain ⟨entry, count, entA, entB⟩ := paired_entry a b pub
  obtain ⟨scan, bound, scanA, scanB⟩ := paired_search a b pub
  have same : significant a.cpu = significant b.cpu := congrArg (fun e : ExponentWords => rounds e.value 256) pub.exponent
  by_cases zero : significant a.cpu = 0
  · have zeroB : significant b.cpu = 0 := same.symm.trans zero
    have onlyA : bodyEnd a.cpu = scanned a.cpu := if_pos zero
    have onlyB : bodyEnd b.cpu = scanned b.cpu := if_pos zeroB
    exact ⟨entry ++ scan, by simp [List.length_append, count, bound, mainCount, ← show significant a.cpu = rounds (exponentAt a.cpu).value 256 from rfl, zero, roundsCount],
      onlyA.symm ▸ entA.append scanA, onlyB.symm ▸ entB.append scanB⟩
  · have more := Nat.pos_of_ne_zero zero
    have moreB := same ▸ more
    have upper := rounds_le (exponentAt a.cpu).value 256
    change significant a.cpu ≤ 256 at upper
    obtain ⟨sa⟩ := a.scanResult
    obtain ⟨sb⟩ := b.scanResult
    have initialS := initialization_result a.cpu a.initialGrants
    have initialT := initialization_result b.cpu b.initialGrants
    have stack := sa.stack.trans ((congrArg (· - 192#64) pub.stack).trans sb.stack.symm)
    have startA := scan_for (exponentAt a.cpu) (initialized a.cpu) 255 (by decide)
      (initialS.1.trans (congrArg (· + 0x60#64) a.pc)) a.started.code a.started.exponent a.started.live initialS.2.2.2.1
    have startB := scan_for (exponentAt b.cpu) (initialized b.cpu) 255 (by decide)
      (initialT.1.trans (congrArg (· + 0x60#64) b.pc)) b.started.code b.started.exponent b.started.live initialT.2.2.2.1
    have table := startA.frame.exponent.trans (initialS.2.2.2.2.2.1.trans
      (pub.exponentPointer.trans (startB.frame.exponent.trans initialT.2.2.2.2.2.1).symm))
    have ra := scanned_ready a sa more
    have rb : RoundReady base (exponentAt a.cpu) (scanned b.cpu) (significant a.cpu - 1) :=
      pub.exponent.symm ▸ same.symm ▸ scanned_ready b sb moreB
    obtain ⟨events, restBound, runA, runB⟩ := paired_rounds ra rb (by omega) stack table
    rw [show exponentAt a.cpu = exponentAt b.cpu from pub.exponent, same] at runB
    have afterA : bodyEnd a.cpu = runRounds (exponentAt a.cpu) (significant a.cpu - 1) (scanned a.cpu) := if_neg zero
    have afterB : bodyEnd b.cpu = runRounds (exponentAt b.cpu) (significant b.cpu - 1) (scanned b.cpu) :=
      if_neg (Nat.ne_of_gt moreB)
    exact ⟨(entry ++ scan) ++ events, by rw [List.length_append, List.length_append, count, bound, restBound, Nat.sub_add_cancel more]; rfl,
      afterA.symm ▸ (entA.append scanA).append runA, afterB.symm ▸ (entB.append scanB).append runB⟩

end Crypto.Kzg.FrPow.ARM64
