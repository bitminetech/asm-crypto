import Proofs.AES128CTR.X86WrapperRegions
import Proofs.AES128CTR.X86ExpandReplay
import Proofs.AES128CTR.X86CtrXorReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (immediate_effect)

set_option maxRecDepth 8192 in
theorem wrapper_success_fragments_checked :
    checkFragment .wrapper 0x36 (wrapperExpandArgs ++ [wrapperExpandCall]) = true ∧
    checkFragment .wrapper 0x41 (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) = true ∧
    checkFragment .wrapper 0x6a [wrapperSuccessStatus] = true := by
  decide +kernel

def wrapperSuccessTailEvents (encrypted : Cpu) : List Event :=
  observations [wrapperSuccessStatus] encrypted ++ observations (returnCode 712#64 7) (step wrapperSuccessStatus encrypted)

def wrapperSuccessEvents (s : Cpu) : List Event :=
  ((((wrapperGuardEvents s ++ observations (wrapperExpandArgs ++ [wrapperExpandCall]) (wrapperGuard s)) ++
    expandEvents (wrapperExpandEntry (wrapperGuard s))) ++
    observations (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) (wrapperExpanded s)) ++
    ctrXorEvents (wrapperReady s) .full) ++ wrapperSuccessTailEvents (wrapperXorOutput s)

structure WrapperCalleeRuns (base : Val) (a : Authority) (s : Cpu) (expandBudget xorBudget : Nat) : Prop where
  expand : CtrCodeLoaded base (wrapperExpandEntry (wrapperGuard s)) →
    CtrNativeRun base a (wrapperExpandEntry (wrapperGuard s)) (expandEvents (wrapperExpandEntry (wrapperGuard s))) (wrapperExpanded s) ∧
      (expandEvents (wrapperExpandEntry (wrapperGuard s))).length ≤ expandBudget
  xor : CtrCodeLoaded base (wrapperReady s) →
    CtrNativeRun base a (wrapperReady s) (ctrXorEvents (wrapperReady s) .full) (wrapperXorOutput s) ∧
      (ctrXorEvents (wrapperReady s) .full).length ≤ xorBudget
  xorReturn : (wrapperXorOutput s).rip = wrapperPC base 0x6a
  xorStack : (wrapperXorOutput s).regs.get .rsp = wrapperStack s
  xorLive : (wrapperXorOutput s).ms = none

private theorem xor_entry_code (s : Cpu) :
    execute (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) (wrapperExpanded s) = wrapperReady s := by
  simp only [List.append_assoc, execute, List.foldl_append, wrapperReady, wrapperHeader, wrapperXorEntry]

set_option maxRecDepth 8192 in
private theorem success_tail (base : Val) (s encrypted : Cpu) (a : Authority) {inputExtent outputExtent : Nat}
    (regions : WrapperEntryRegions a s inputExtent outputExtent)
    (live : encrypted.ms = none) (pc : encrypted.rip = wrapperPC base 0x6a)
    (stack : encrypted.regs.get .rsp = wrapperStack s)
    (returnedLive : (wrapperReturn (step wrapperSuccessStatus encrypted)).ms = none)
    (code : CtrCodeLoaded base encrypted) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a encrypted (wrapperSuccessTailEvents encrypted) (wrapperReturn (step wrapperSuccessStatus encrypted)) := by
  let ready := step wrapperSuccessStatus encrypted
  have readyShape : ready = {encrypted with regs := encrypted.regs.set .rax 0#64, rip := encrypted.rip + 5#64} :=
    immediate_effect _ _ _ rfl live
  have readyLive : ready.ms = none := by rw [readyShape]; exact live
  have data : DataGrants a [wrapperSuccessStatus] encrypted := ⟨⟨[], rfl, by simp⟩, True.intro⟩
  have setStatus := fragment_observed wrapper_success_fragments_checked.2.2
    (pc.trans (wrapper_at base 0x6a)) code entry data (show (execute [wrapperSuccessStatus] encrypted).ms = none from readyLive)
  have statusStep : CtrNativeRun base a encrypted (observations [wrapperSuccessStatus] encrypted) ready := setStatus
  have readyStack : ready.regs.get .rsp = wrapperStack s := by
    rw [readyShape, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), stack]
  have readyPC : ready.rip = wrapperPC base 0x6f := by rw [readyShape, pc, wrapper_pc_plus]
  have returnData := wrapper_epilogue_data_of_regions regions readyLive readyStack
  have returned := fragment_observed wrapper_fragments_checked.2.2.2.2
    (readyPC.trans (wrapper_at base 0x6f)) (statusStep.keeps_code entry code) entry returnData
    (show (execute (returnCode 712#64 7) ready).ms = none from returnedLive)
  exact statusStep.append returned

attribute [local irreducible] wrapperExpanded wrapperReady wrapperXorOutput wrapperSuccessReady wrapperGuard

set_option maxRecDepth 8192 in
theorem wrapper_success_observed (base : Val) (s : Cpu) (a : Authority) (key : AES128Key) (input : ByteArray)
    {inputExtent outputExtent : Nat} (regions : WrapperEntryRegions a s inputExtent outputExtent)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess base s key) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a)
    (expandData : DataGrants a (wrapperExpandArgs ++ [wrapperExpandCall]) (wrapperGuard s))
    (headerData : DataGrants a (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) (wrapperExpanded s))
    {expandBudget xorBudget : Nat} (calls : WrapperCalleeRuns base a s expandBudget xorBudget) :
    CtrNativeRun base a s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 40 + expandBudget + xorBudget ∧
      WrapperSuccessResult s (executeCtrSuccess s) key input := by
  have target := access.setup.expand.failure
  have regionsEntry := wrapper_entry_grants_of_regions regions live
  obtain ⟨guarded, frontSize⟩ := wrapper_guard_observed base s a regionsEntry live pc target code entry
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s live pc regionsEntry.fields target
  have pass : (wrapperGuard s).rip = wrapperPC base 0x36 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have frontLength : (wrapperGuardEvents s).length = 18 := by rw [frontSize, if_neg (show ¬ (wrapperOutputCapacity s).toNat < 24 by omega)]
  have expandShape := wrapper_expand_call_effect base (wrapperGuard s) guard.live pass access.setup.expand.expansion
  have expandAlive : (wrapperExpandEntry (wrapperGuard s)).ms = none := (congrArg Cpu.ms expandShape).trans guard.live
  have expandedCall := fragment_observed wrapper_success_fragments_checked.1
    (pass.trans (wrapper_at base 0x36)) (guarded.keeps_code entry code) entry expandData expandAlive
  have beforeExpand := guarded.append expandedCall
  obtain ⟨expandedRun, expandSize⟩ := calls.expand (beforeExpand.keeps_code entry code)
  have expanded := beforeExpand.append expandedRun
  have expandEffect := wrapper_expand_effect base s key live pc room access.setup.expand encodedKey
  have readyEffect := wrapper_ready_effect base s key live pc room access.setup encodedKey
  have readyAlive : (execute (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) (wrapperExpanded s)).ms = none := by
    rw [xor_entry_code]
    exact readyEffect.live
  have xorCall := fragment_observed wrapper_success_fragments_checked.2.1
    (expandEffect.pc.trans (wrapper_at base 0x41)) (expanded.keeps_code entry code) entry headerData readyAlive
  rw [xor_entry_code] at xorCall
  have beforeXor := expanded.append xorCall
  obtain ⟨xorRun, xorSize⟩ := calls.xor (beforeXor.keeps_code entry code)
  have encrypted := beforeXor.append xorRun
  have result := wrapper_success_effect base s key input live pc link room length encodedKey encodedInput access
  have returnLive : (wrapperReturn (step wrapperSuccessStatus (wrapperXorOutput s))).ms = none := by
    simpa only [executeCtrSuccess, wrapperSuccessReady] using result.live
  have returned := success_tail base s (wrapperXorOutput s) a regions
    calls.xorLive calls.xorReturn calls.xorStack returnLive (encrypted.keeps_code entry code) entry
  have finish : CtrNativeRun base a (wrapperXorOutput s) (wrapperSuccessTailEvents (wrapperXorOutput s)) (executeCtrSuccess s) := by
    simpa only [executeCtrSuccess, wrapperSuccessReady] using returned
  refine ⟨encrypted.append finish, ?_, result⟩
  simp only [wrapperSuccessEvents, wrapperSuccessTailEvents, List.length_append, observations_length, frontLength,
    List.length_singleton, show (returnCode 712#64 7).length = 8 from rfl,
    show (wrapperExpandArgs ++ [wrapperExpandCall]).length = 3 from rfl,
    show (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]).length = 10 from rfl]
  omega

end Crypto.AES128CTR.X86_64
