import Proofs.BlsFpPow.ARMStandardSeedsPublic
import Proofs.BlsFpPow.ARMStandardFromTablePublic
import Proofs.BlsFpPow.ARMStandardOutputPublic
import Proofs.BlsFpPow.ARMStandardReturnPublic
import Proofs.BlsFpPow.ARMStandardFunctional

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpPow.ARM64 (savedArea fullStack)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member subregion_valid)
open EthLib.Cryptography.Bls (Fp)

private theorem output_return_area {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (entry : RoundEntry c s a 0 c.exponentWords.value)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (mul : (imageAt base .product).CodeLoaded s.mem) :
    ReturnArea c (outputResult s) := by
  obtain ⟨_, output, _, other, _, stack, _, _, _, _⟩ := output_copy_exact c a entry code mul
  have saveValid : (savedArea c.cpu).Valid := subregion_valid c.validStack (by change 848 + 96 ≤ 944; decide)
  refine ⟨stack.trans entry.work.stack, ?_, ?_⟩
  · intro i
    apply linked_keeps_read output
    apply entry.work.readable
    exact caller_region_read _ _ saveValid
      (fun p here => c.stackRead p (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) here))
      _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro p saved
    have inside : (fullStack c.cpu).Contains p := subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) saved
    exact (other p (fun written => c.stackOutput p ⟨inside, written⟩)).trans (entry.work.saved p saved)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem finish_functional {base : Word} (c : Invocation base) {s : State}
    (entry : RoundEntry c s (fpInput c) 0 c.exponentWords.value)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (mul : (imageAt base .product).CodeLoaded s.mem)
    {events : List InstructionObservation}
    (whole : LinkedExecution (imageAt base) c.cpu events (runDecoded Crypto.BlsFpPow.ARM64.leave (outputResult s))) :
    FunctionalResult c (runDecoded Crypto.BlsFpPow.ARM64.leave (outputResult s)) := by
  obtain ⟨_, _, value, other, _, stack, live, status, _, _⟩ := output_copy_exact c (fpInput c) entry code mul
  have area := output_return_area c (fpInput c) entry code mul
  have returned := restore_saved c area
  have frameZero := (return_frame (outputResult s)).regs 0#5 (by decide)
  have abi := serial_abi c whole returned.sp returned.preserved
  refine ⟨?_, returned.pc, returned.status.trans live, frameZero.trans status, abi, ?_⟩
  · unfold resultBytes encoded
    rw [returned.memory, value]
    unfold reference inputBytes exponentBytes exponentValue
    rw [decode_encoded, decode_encoded]
    rfl
  · intro p outside outputApart
    rw [returned.memory]
    exact (other p outputApart).trans (entry.work.sameOutsideStack p outside)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem whole_paired {base : Word} (c d : Invocation base)
    (seed : SeedPublic c d) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (destination : (outputArea c.cpu).base = (outputArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value)
    (link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr) :
    ∃ outS outT events, events.length ≤ 230000 ∧
      LinkedExecution (imageAt base) c.cpu events outS ∧ LinkedExecution (imageAt base) d.cpu events outT ∧
      FunctionalResult c outS ∧ FunctionalResult d outT := by
  obtain ⟨s, t, initial, firstCount, one, two, first, second⟩ := tables_begin_paired seed
  obtain ⟨u, v, tables, tableCount, three, four, tableS, tableT⟩ := table_loop_paired 14 (by decide) first second
    (one.keeps_code c.wrapperLoaded) (two.keeps_code d.wrapperLoaded)
    (one.keeps_code c.productLoaded) (two.keeps_code d.productLoaded) seed.stack
  have setupS := one.append three
  have setupT := two.append four
  obtain ⟨p, q, computation, count, five, six, resultS, resultT⟩ := from_table_paired tableS tableT
    (setupS.keeps_code c.wrapperLoaded) (setupT.keeps_code d.wrapperLoaded)
    (setupS.keeps_code c.productLoaded) (setupT.keeps_code d.productLoaded) seed.stack address exponent
  have bodyS := setupS.append five
  have bodyT := setupT.append six
  have wcS := bodyS.keeps_code c.wrapperLoaded
  have wcT := bodyT.keeps_code d.wrapperLoaded
  have mcS := bodyS.keeps_code c.productLoaded
  have mcT := bodyT.keeps_code d.productLoaded
  obtain ⟨writes, writeCount, seven, eight⟩ := output_paired resultS resultT wcS wcT seed.stack destination
  obtain ⟨_, _, _, _, pcS, _, liveS, _, codeS, _⟩ := output_copy_exact c (fpInput c) resultS wcS mcS
  obtain ⟨_, _, _, _, pcT, _, liveT, _, codeT, _⟩ := output_copy_exact d (fpInput d) resultT wcT mcT
  have areaS := output_return_area c (fpInput c) resultS wcS mcS
  have areaT := output_return_area d (fpInput d) resultT wcT mcT
  obtain ⟨last, lastCount, nine, ten⟩ := ReturnArea.paired areaS areaT pcS pcT liveS liveT codeS codeT seed.stack link
  have walkS := (bodyS.append seven).append nine
  have walkT := (bodyT.append eight).append ten
  refine ⟨_, _, (((initial ++ tables) ++ computation) ++ writes) ++ last, ?_, walkS, walkT,
    finish_functional c resultS wcS mcS walkS, finish_functional d resultT wcT mcT walkT⟩
  simp only [List.length_append, firstCount, tableCount, writeCount, lastCount] at *
  omega

end Crypto.BlsFpPow.ARM64.Standard
