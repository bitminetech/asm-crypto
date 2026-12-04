import Proofs.X25519.X86InverseImages
import Proofs.X25519.X86FinalSwap
import Proofs.X25519.X86FinalLoad
import Proofs.X25519.X86EntryChain

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Invert.X86_64 (CodeState CodeRights TableRights)
open Crypto.X25519.Add.X86_64 (resultWords)
open EthLib.Base.ByteOrder (ofLE)

theorem LoopRun.destination {base : Val} {a : Authority} {scalar n : Nat} {previous last : Bool}
    {s out : Cpu} (loop : LoopRun base a scalar n previous s last out) :
    out.regs.get .rbp = s.regs.get .rbp := by
  induction loop with
  | last round => exact round.destination
  | more _ first _ rest => exact rest.trans first.destination

structure AffineBody (base : Val) (authority : Authority) (entry out : Cpu) : Prop where
  parts : ∃ ladder swapped inverted last,
    LoopRun base authority (decodeScalar (scalarWords entry).bytes) 254 false (afterInput entry) last ladder ∧
    SwapPair base authority 20 21 last (execute finalMask ladder) swapped ∧
    InverseCall base authority swapped inverted ∧
    InvokedWork base authority finalProductSite (.mul .temp .x2 .temp) inverted out
  coordinate : ofLE (resultWords (reducedOutput out)).bytes = sharedCoordinate
    (scalarWords entry).bytes (coordinateWords entry).bytes
  destination : out.regs.get .rbp = entry.regs.get .rdx
  pc : out.rip = base + 901#64
  stack : out.regs.get .rsp = entry.regs.get .rsp
  live : out.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem run_affine_body {base : Val} {authority : Authority} {entry : Cpu}
    (setup : InputEntry entry) (pc : entry.rip = base + 17#64)
    (ready : WorkReady base authority (afterInput entry))
    (area : InverseArea authority (entry.regs.get .rsp))
    (inverseImages : CodeState (inverseBase base) (afterInput entry))
    (inverseRights : CodeRights (inverseBase base) authority)
    (tableRights : TableRights (inverseBase base) authority) :
    ∃ out, AffineBody base authority entry out := by
  let scalar := decodeScalar (scalarWords entry).bytes
  obtain ⟨ladder, last, run, lastReady, lastPC, lastSp, lastBit⟩ :=
    run_ladder_loop scalar 254 (by decide) false (afterInput entry) (setup.loop_start pc ready)
  have relation := run.refines
  have initialized := setup.initialized
  rw [initialized.coordinate, initialized.points] at relation
  obtain ⟨swapped, finalSwaps, selected, swapPC, swapSp, swapDest⟩ :=
    run_final_swaps last lastPC lastReady lastBit
  have prepPC : swapped.rip = base + BitVec.ofNat 64 (prepareOffset inverseSite) := swapPC
  have target : canonical (calleeAddress base inverseSite) = true := by
    have h := (inverseRights.caller.code 0 (by decide +kernel)).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have prepare := call_effect inverseSite finalSwaps.granted.live prepPC target
  have resume : canonical (base + 875#64) = true := by
    have resume := finalSwaps.granted.resume inverseSite
    change canonical (base + 870#64 + 5#64) = true at resume
    simpa only [BitVec.add_assoc] using resume
  have empty := final_mask ladder lastReady.live last lastBit
  have masked : WorkReady base authority (execute finalMask ladder) := by
    refine lastReady.same_state empty.2.2.1 ?_ empty.2.2.2
    rw [empty.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have before := readonly_loop run ready
  have after := readonly_pair finalSwaps masked
  have during := readonly_call prepare finalSwaps.granted
  have kept : ReadOnlyFrame authority (afterInput entry) (called inverseSite swapped) := by
    intro p hp
    exact (during p hp).trans ((after p hp).trans
      ((congrArg (fun m : Mem => m.read p) empty.2.2.1).trans (before p hp)))
  have inverseCode := inverse_images_of_readonly kept inverseImages inverseRights tableRights
  have sameStack := swapSp.trans (lastSp.trans setup.stack)
  have validArea : InverseArea authority (swapped.regs.get .rsp) := by rwa [sameStack]
  have inverse := inverse_call prepare inverseCode inverseRights tableRights validArea resume
  obtain ⟨multiplied, product, productPath, arithmetic⟩ := final_product inverse prepare finalSwaps.granted validArea
  have inversion := inverse.answer
  rw [selected] at inversion arithmetic
  have result := reduced_output product.live relation inversion arithmetic
  refine ⟨multiplied, ⟨⟨ladder, swapped, inverseReturn swapped, last, run, finalSwaps, inverse, ⟨product, productPath⟩⟩,
    result, ?_, ?_, product.sp.trans (inverse.stack.trans sameStack), product.live⟩⟩
  · have inverseKeeps : (inverseReturn swapped).regs.get .rbp = swapped.regs.get .rbp :=
      (inverse.nativeSaved 1).trans (prepare.saved .rbp (by simp))
    exact (product.saved .rbp (by simp)).trans (inverseKeeps.trans
      (swapDest.trans (run.destination.trans setup.destination)))
  · exact product.pc.trans (BitVec.add_assoc base 896#64 5#64)

end Crypto.X25519.Ladder.X86_64
