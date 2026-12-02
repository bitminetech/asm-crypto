import Proofs.AES128CTR.X86WrapperSuccessReplay
import Proofs.AES128CTR.X86ExpandReplay
import Proofs.AES128CTR.X86CtrXorReplay
import Proofs.AES128CTR.X86CtrCipherReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.X86_64 (pushedMemory store64_outside returnCode)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect immediate_effect execute_append)

def wrapperXorBudget (s : Cpu) : Nat :=
  26 + (229 + encrypt4Budget) * ctrBatches (ctrXorStart (wrapperReady s))

attribute [local irreducible] wrapperGuard wrapperReady wrapperExpandEntry executeCtrXor wrapperXorOutput wrapperExpanded

set_option maxRecDepth 8192 in
theorem wrapper_expand_params (base : Val) (s : Cpu) (key : AES128Key)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (access : WrapperExpandAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec) :
    let ready := wrapperExpandEntry (wrapperGuard s)
    ready.ms = none ∧ ready.rip = expandPC base 0 ∧ canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true ∧
      (∀ i : Fin 16, ready.mem.read (ready.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec) := by
  let guarded := wrapperGuard s
  let ready := wrapperExpandEntry guarded
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s live pc access.header access.failure
  have atCall : guarded.rip = wrapperPC base 0x36 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have shape := wrapper_expand_call_effect base guarded guard.live atCall access.expansion
  have stack : ready.regs.get .rsp = wrapperStack s - 8#64 := by rw [show ready = _ from shape, Regs.get_set_same, guard.stack]
  have ptr : ready.regs.get .rdi = s.regs.get .rdi := by
    rw [show ready = _ from shape]
    simpa (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same] using guard.key
  have mem : ready.mem = (pushedMemory s 6).writeSize .q (wrapperStack s - 8#64) (wrapperPC base 0x41) := by
    rw [show ready = _ from shape, guard.memory, guard.stack]
  refine ⟨(congrArg Cpu.ms shape).trans guard.live, congrArg Cpu.rip shape, ?_, ?_⟩
  · rw [stack, mem, readSize_writeSize_q]
    exact access.resume
  · intro i
    rw [ptr, mem]
    exact (store64_outside _ _ _ _ (access.keyOutsideLink i)).trans
      ((encrypt4_pushes_outside s _ (access.keyOutsideSaved i)).trans (encoded i))


set_option maxRecDepth 8192 in
private theorem wrapper_xor_run (base : Val) (a : Authority) (s expanded called : Cpu)
    (key : AES128Key) (input : ByteArray) (length : input.size = (wrapperInputCount s).toNat)
    (encoded : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (setup : WrapperReadyEffect base s expanded called key) (access : WrapperSuccessAccess base s key)
    (entry : CtrCodeAuthority base a) (xor : CtrXorReplayAccess base a called .full (aes128Expand key))
    (cipher : ∀ i < ctrBatches (ctrXorStart called),
      let prior := runCtrBatches (ctrXorStart called) .full i
      Encrypt4Permissions base a (ctrEncryptEntry (ctrStaged prior .full))) :
    let out := executeCtrXor called .full
    (CtrCodeLoaded base called → CtrNativeRun base a called (ctrXorEvents called .full) out ∧
      (ctrXorEvents called .full).length ≤ 26 + (229 + encrypt4Budget) * ctrBatches (ctrXorStart called)) ∧
    out.rip = wrapperPC base 0x6a ∧ out.regs.get .rsp = wrapperStack s ∧ out.ms = none := by
  have ret : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from setup.link]
    exact access.returnsFromHelper
  have count : input.size = (called.regs.get .r8).toNat := length.trans (congrArg BitVec.toNat setup.length).symm
  have inputBytes (i : Nat) (hi : i < input.size) : called.mem.read (atByte (called.regs.get .rdx) i) = input[i].toBitVec := by
    rw [show called.regs.get .rdx = _ from setup.source]
    obtain ⟨exterior, saved⟩ := access.sourceOutside i (by rwa [← length])
    exact ((setup.frame _ exterior).trans (encrypt4_pushes_outside s _ saved)).trans (encoded i hi)
  have effect := ctr_xor_leaf_effect base called .full (aes128Expand key) input setup.live setup.pc ret setup.mode count inputBytes xor.helper
  dsimp only at effect
  obtain ⟨_, stack, cursor, active, _, _⟩ := effect
  have finalSP : (executeCtrXor called .full).regs.get .rsp = wrapperStack s := by
    rw [show (executeCtrXor called .full).regs.get .rsp = _ from stack, show called.regs.get .rsp = _ from setup.stack, BitVec.sub_add_cancel]
  refine ⟨?_, cursor.trans setup.link, finalSP, active⟩
  intro code
  exact ctr_xor_observed base a called .full (aes128Expand key) input encrypt4Budget setup.live setup.pc ret setup.mode count
    inputBytes xor code entry (fun i inside =>
      ctr_cipher_native base a _ .full entry (xor.iteration i inside).execute.encrypt (cipher i inside))

set_option maxRecDepth 8192 in
theorem wrapper_callee_runs (base : Val) (a : Authority) (s : Cpu) (key : AES128Key) (input : ByteArray)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess base s key) (entry : CtrCodeAuthority base a)
    (expand : ExpandPermissions base a (wrapperExpandEntry (wrapperGuard s)))
    (xor : CtrXorReplayAccess base a (wrapperReady s) .full (aes128Expand key))
    (cipher : ∀ i < ctrBatches (ctrXorStart (wrapperReady s)),
      let prior := runCtrBatches (ctrXorStart (wrapperReady s)) .full i
      Encrypt4Permissions base a (ctrEncryptEntry (ctrStaged prior .full))) :
    WrapperCalleeRuns base a s expandBudget (wrapperXorBudget s) := by
  have setup := wrapper_ready_effect base s key live pc room access.setup encodedKey
  obtain ⟨ran, cursor, stack, active⟩ :=
    wrapper_xor_run base a s (wrapperExpanded s) (wrapperReady s) key input length encodedInput setup access entry xor cipher
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro code
    obtain ⟨running, atExpand, back, keyBytes⟩ := wrapper_expand_params base s key live pc room access.setup.expand encodedKey
    simpa only [wrapperExpanded] using expand_observed base a (wrapperExpandEntry (wrapperGuard s)) key running atExpand back
      access.setup.expand.leaf keyBytes expand code entry
  · simpa only [wrapperXorOutput, wrapperXorBudget] using ran
  · simpa only [wrapperXorOutput] using cursor
  · simpa only [wrapperXorOutput] using stack
  · simpa only [wrapperXorOutput] using active


structure WrapperSuccessReplayAccess (base : Val) (a : Authority) (s : Cpu) (key : AES128Key) : Prop where
  execute : WrapperSuccessAccess base s key
  expand : ExpandPermissions base a (wrapperExpandEntry (wrapperGuard s))
  xor : CtrXorReplayAccess base a (wrapperReady s) .full (aes128Expand key)
  cipher : ∀ i < ctrBatches (ctrXorStart (wrapperReady s)),
    Encrypt4Permissions base a (ctrEncryptEntry (ctrStaged (runCtrBatches (ctrXorStart (wrapperReady s)) .full i) .full))
  expandData : DataGrants a (wrapperExpandArgs ++ [wrapperExpandCall]) (wrapperGuard s)
  headerData : DataGrants a (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) (wrapperExpanded s)

set_option maxRecDepth 8192 in
theorem wrapper_success_replayed (base : Val) (s : Cpu) (a : Authority) (key : AES128Key) (input : ByteArray)
    {inputExtent outputExtent : Nat} (regions : WrapperEntryRegions a s inputExtent outputExtent)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessReplayAccess base a s key) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 40 + expandBudget + wrapperXorBudget s ∧ WrapperSuccessResult s (executeCtrSuccess s) key input :=
  wrapper_success_observed base s a key input regions live pc link room length encodedKey encodedInput access.execute
    code entry access.expandData access.headerData
    (wrapper_callee_runs base a s key input live pc room length encodedKey encodedInput access.execute entry
      access.expand access.xor access.cipher)

set_option maxRecDepth 8192 in
private theorem wrapper_expansion_public (base : Val) {s t : Cpu} (same : WrapperPublic s t)
    (pc : s.rip = wrapperPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (roomS : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (roomT : 24 + (wrapperInputCount t).toNat ≤ (wrapperOutputCapacity t).toNat)
    (keyS keyT : AES128Key)
    (byteS : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = keyS[i].toBitVec)
    (byteT : ∀ i : Fin 16, t.mem.read (atByte (t.regs.get .rdi) i.val) = keyT[i].toBitVec)
    (a : WrapperExpandAccess base s) (b : WrapperExpandAccess base t) :
    observations (wrapperExpandArgs ++ [wrapperExpandCall]) (wrapperGuard s) =
      observations (wrapperExpandArgs ++ [wrapperExpandCall]) (wrapperGuard t) ∧
    expandEvents (wrapperExpandEntry (wrapperGuard s)) = expandEvents (wrapperExpandEntry (wrapperGuard t)) := by
  have pcT := same.registers.pc.symm.trans pc
  obtain ⟨left, condS⟩ := wrapper_guard_effect base s liveS pc a.header a.failure
  obtain ⟨right, condT⟩ := wrapper_guard_effect base t liveT pcT b.header b.failure
  have atS : (wrapperGuard s).rip = wrapperPC base 0x36 := by rw [condS, if_neg (Nat.not_lt_of_le roomS)]
  have atT : (wrapperGuard t).rip = wrapperPC base 0x36 := by rw [condT, if_neg (Nat.not_lt_of_le roomT)]
  have stack := wrapper_stack_public same
  have guardSP := left.stack.trans (stack.trans right.stack.symm)
  have args (u : Cpu) (live : u.ms = none) :
      (execute wrapperExpandArgs u).ms = none ∧ (execute wrapperExpandArgs u).regs.get .rsp = u.regs.get .rsp := by
    change (step (move .rsi .rsp) (step (move .rdi .rbx) u)).ms = none ∧
      (step (move .rsi .rsp) (step (move .rdi .rbx) u)).regs.get .rsp = _
    rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
    exact ⟨live, by simp (config := {decide := true}) only [Regs.get_set_ne]⟩
  have argsS := args (wrapperGuard s) left.live
  have argsT := args (wrapperGuard t) right.live
  have call := direct_call_public (args := wrapperExpandArgs) 0x49f#64 (atS.trans atT.symm) (by decide +kernel)
    argsS.1 argsT.1 (argsS.2.trans (guardSP.trans argsT.2.symm))
  have shapeS := wrapper_expand_call_effect base (wrapperGuard s) left.live atS a.expansion
  have shapeT := wrapper_expand_call_effect base (wrapperGuard t) right.live atT b.expansion
  have setup : PublicRegisters expandPublicRegisters (wrapperExpandEntry (wrapperGuard s)) (wrapperExpandEntry (wrapperGuard t)) := by
    refine ⟨(congrArg Cpu.rip shapeS).trans (congrArg Cpu.rip shapeT).symm, ?_⟩
    intro r member
    simp only [expandPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [shapeS, shapeT]
    rcases member with rfl | rfl | rfl <;> simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
    · rw [guardSP]
    · rw [left.key, right.key, same.registers.values .rdi (by simp [wrapperPublicRegisters])]
    · exact guardSP
  obtain ⟨activeS, cursorS, _, bytesS⟩ := wrapper_expand_params base s keyS liveS pc roomS a byteS
  obtain ⟨activeT, _, _, bytesT⟩ := wrapper_expand_params base t keyT liveT pcT roomT b byteT
  exact ⟨call, expand_public_trace base setup cursorS activeS activeT keyS keyT a.leaf.work b.leaf.work bytesS bytesT⟩

def wrapperExpandedPublicRegisters : List GPR := [.rsp, .r12, .r13]

set_option maxRecDepth 8192 in
private theorem wrapper_header_call_public {s t : Cpu} (same : PublicRegisters wrapperExpandedPublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) s =
      observations (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) t := by
  let headerS := execute wrapperHeaderCode s
  let headerT := execute wrapperHeaderCode t
  let read := wrapperXorArgs.take 3
  let args := wrapperXorArgs.drop 3
  let loadedS := execute read headerS
  let loadedT := execute read headerT
  have writeS := wrapper_header_effect s liveS
  have writeT := wrapper_header_effect t liveT
  have activeS : headerS.ms = none := (congrArg Cpu.ms writeS).trans liveS
  have activeT : headerT.ms = none := (congrArg Cpu.ms writeT).trans liveT
  have keepHeader : [.r13] ⊆ wrapperExpandedPublicRegisters := by
    intro r h
    rw [List.mem_singleton.mp h]
    simp [wrapperExpandedPublicRegisters]
  have head := (public_fragment (ops := wrapperHeaderCode) (same.restrict keepHeader) (by decide +kernel) activeS activeT).1
  have readState : PublicRegisters [.r12] headerS headerT := by
    refine ⟨by rw [show headerS = _ from writeS, show headerT = _ from writeT]; exact congrArg (· + 12#64) same.pc, ?_⟩
    intro r member
    rw [List.mem_singleton.mp member, show headerS = _ from writeS, show headerT = _ from writeT]
    exact same.values .r12 (by simp [wrapperExpandedPublicRegisters])
  have layoutS := wrapper_xor_args_effect headerS activeS
  have layoutT := wrapper_xor_args_effect headerT activeT
  have shape : read ++ args = wrapperXorArgs := List.take_append_drop 3 _
  have runS : (execute args loadedS).ms = none := by rw [show loadedS = _ from rfl, ← execute_append, shape]; exact layoutS.2.2.1
  have runT : (execute args loadedT).ms = none := by rw [show loadedT = _ from rfl, ← execute_append, shape]; exact layoutT.2.2.1
  have readS : loadedS.ms = none := Crypto.Poly1305.X86_64.execute_live_before args loadedS runS
  have readT : loadedT.ms = none := Crypto.Poly1305.X86_64.execute_live_before args loadedT runT
  obtain ⟨readEvents, next⟩ := public_fragment (ops := read) readState (by decide +kernel) readS readT
  have spS : (execute args loadedS).regs.get .rsp = s.regs.get .rsp := by
    rw [show loadedS = _ from rfl, ← execute_append, shape, layoutS.1, show headerS = _ from writeS]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have spT : (execute args loadedT).regs.get .rsp = t.regs.get .rsp := by
    rw [show loadedT = _ from rfl, ← execute_append, shape, layoutT.1, show headerT = _ from writeT]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have invoke := direct_call_public (args := args) 0x5e6#64 next.pc (by decide +kernel) runS runT
    (spS.trans ((same.values .rsp (by simp [wrapperExpandedPublicRegisters])).trans spT.symm))
  simp only [← shape, List.append_assoc, observations_append]
  exact congrArg₂ List.append head (congrArg₂ List.append readEvents invoke)

set_option maxRecDepth 8192 in
private theorem wrapper_helper_return (base : Val) (s expanded called : Cpu) (key : AES128Key) (input : ByteArray)
    (length : input.size = (wrapperInputCount s).toNat)
    (encoded : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (setup : WrapperReadyEffect base s expanded called key) (access : WrapperSuccessAccess base s key)
    (helper : CtrXorLeafAccess base called .full (aes128Expand key)) :
    let out := executeCtrXor called .full
    out.rip = wrapperPC base 0x6a ∧ out.regs.get .rsp = wrapperStack s ∧ out.ms = none := by
  have back : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from setup.link]
    exact access.returnsFromHelper
  have count : input.size = (called.regs.get .r8).toNat := length.trans (congrArg BitVec.toNat setup.length).symm
  have argument (i : Nat) (inside : i < input.size) : called.mem.read (atByte (called.regs.get .rdx) i) = input[i].toBitVec := by
    rw [show called.regs.get .rdx = _ from setup.source]
    obtain ⟨outside, saved⟩ := access.sourceOutside i (by rwa [← length])
    exact ((setup.frame _ outside).trans (encrypt4_pushes_outside s _ saved)).trans (encoded i inside)
  have effect := ctr_xor_leaf_effect base called .full (aes128Expand key) input setup.live setup.pc back setup.mode count argument helper
  dsimp only at effect
  generalize executeCtrXor called .full = out at effect ⊢
  obtain ⟨_, sp, pc, live, _, _⟩ := effect
  refine ⟨pc.trans setup.link, ?_, live⟩
  rw [sp, show called.regs.get .rsp = _ from setup.stack, BitVec.sub_add_cancel]

private theorem wrapper_success_tail_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (goS : s.ms = none) (goT : t.ms = none) :
    wrapperSuccessTailEvents s = wrapperSuccessTailEvents t := by
  have status : observations [wrapperSuccessStatus] s = observations [wrapperSuccessStatus] t := by
    change [(s.rip, wrapperSuccessStatus, [])] = [(t.rip, wrapperSuccessStatus, [])]
    rw [pc]
  have setS := immediate_effect s .rax 0#64 rfl goS
  have setT := immediate_effect t .rax 0#64 rfl goT
  have readyStack : (step wrapperSuccessStatus s).regs.get .rsp = (step wrapperSuccessStatus t).regs.get .rsp := by
    rw [show step wrapperSuccessStatus s = _ from setS, show step wrapperSuccessStatus t = _ from setT,
      Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ GPR.rsp), Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ GPR.rsp), stack]
  have readyPC : (step wrapperSuccessStatus s).rip = (step wrapperSuccessStatus t).rip := by
    rw [show step wrapperSuccessStatus s = _ from setS, show step wrapperSuccessStatus t = _ from setT]
    exact congrArg (· + 5#64) pc
  have finish := caller_return_public 712#64 7 readyPC readyStack ((congrArg Cpu.ms setS).trans goS) ((congrArg Cpu.ms setT).trans goT)
  exact congrArg₂ List.append status finish

set_option maxRecDepth 8192 in
theorem wrapper_success_public_trace (base : Val) {s t : Cpu} (same : WrapperPublic s t)
    (pc : s.rip = wrapperPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (keyS keyT : AES128Key) (inputS inputT : ByteArray)
    (lengthS : inputS.size = (wrapperInputCount s).toNat) (lengthT : inputT.size = (wrapperInputCount t).toNat)
    (keyBytesS : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = keyS[i].toBitVec)
    (keyBytesT : ∀ i : Fin 16, t.mem.read (atByte (t.regs.get .rdi) i.val) = keyT[i].toBitVec)
    (inputBytesS : ∀ i (hi : i < inputS.size), s.mem.read (atByte (wrapperSource s) i) = inputS[i].toBitVec)
    (inputBytesT : ∀ i (hi : i < inputT.size), t.mem.read (atByte (wrapperSource t) i) = inputT[i].toBitVec)
    (a : WrapperSuccessAccess base s keyS) (b : WrapperSuccessAccess base t keyT) :
    wrapperSuccessEvents s = wrapperSuccessEvents t := by
  have pcT := same.registers.pc.symm.trans pc
  have roomT : 24 + (wrapperInputCount t).toNat ≤ (wrapperOutputCapacity t).toNat := by rwa [← same.capacity, ← same.count]
  have guard := wrapper_guard_public_trace base same pc liveS liveT a.setup.expand.header b.setup.expand.header a.setup.expand.failure
  obtain ⟨call, expansion⟩ := wrapper_expansion_public base same pc liveS liveT room roomT keyS keyT keyBytesS keyBytesT
    a.setup.expand b.setup.expand
  have expandedS := wrapper_expand_effect base s keyS liveS pc room a.setup.expand keyBytesS
  have expandedT := wrapper_expand_effect base t keyT liveT pcT roomT b.setup.expand keyBytesT
  have stack := wrapper_stack_public same
  have input := same.registers.values .rdx (by simp [wrapperPublicRegisters])
  have target := same.registers.values .rcx (by simp [wrapperPublicRegisters])
  have counter := same.registers.values .rsi (by simp [wrapperPublicRegisters])
  have expanded : PublicRegisters wrapperExpandedPublicRegisters (wrapperExpanded s) (wrapperExpanded t) := by
    refine ⟨expandedS.pc.trans expandedT.pc.symm, ?_⟩
    intro r member
    simp only [wrapperExpandedPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact expandedS.stack.trans (stack.trans expandedT.stack.symm)
    · exact expandedS.input.trans (input.trans expandedT.input.symm)
    · exact expandedS.target.trans (target.trans expandedT.target.symm)
  have headers := wrapper_header_call_public expanded expandedS.live expandedT.live
  have setupS := wrapper_ready_effect base s keyS liveS pc room a.setup keyBytesS
  have setupT := wrapper_ready_effect base t keyT liveT pcT roomT b.setup keyBytesT
  have helper : PublicRegisters ctrXorPublicRegisters (wrapperReady s) (wrapperReady t) := by
    refine ⟨setupS.pc.trans setupT.pc.symm, ?_⟩
    intro r member
    simp only [ctrXorPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [setupS.stack, setupT.stack, stack]
    · exact setupS.schedulePtr.trans (stack.trans setupT.schedulePtr.symm)
    · exact setupS.counter.trans (counter.trans setupT.counter.symm)
    · rw [setupS.source, setupT.source, wrapperSource, wrapperSource, same.offset, input]
    · rw [setupS.target, setupT.target, wrapperTarget, wrapperTarget, target]
    · exact setupS.length.trans (same.count.trans setupT.length.symm)
    · exact setupS.mode.trans setupT.mode.symm
  have xorTrace := ctr_xor_public_trace base .full helper setupS.pc setupS.live setupT.live setupS.mode
    (aes128Expand keyS) (aes128Expand keyT) a.helper b.helper
  have returnS : (wrapperXorOutput s).rip = wrapperPC base 0x6a ∧
      (wrapperXorOutput s).regs.get .rsp = wrapperStack s ∧ (wrapperXorOutput s).ms = none := by
    simpa only [wrapperXorOutput] using wrapper_helper_return base s (wrapperExpanded s) (wrapperReady s) keyS inputS
      lengthS inputBytesS setupS a a.helper
  have returnT : (wrapperXorOutput t).rip = wrapperPC base 0x6a ∧
      (wrapperXorOutput t).regs.get .rsp = wrapperStack t ∧ (wrapperXorOutput t).ms = none := by
    simpa only [wrapperXorOutput] using wrapper_helper_return base t (wrapperExpanded t) (wrapperReady t) keyT inputT
      lengthT inputBytesT setupT b b.helper
  obtain ⟨retS, spS, goS⟩ := returnS
  obtain ⟨retT, spT, goT⟩ := returnT
  have tail := wrapper_success_tail_public (s := wrapperXorOutput s) (t := wrapperXorOutput t)
    (retS.trans retT.symm) (spS.trans (stack.trans spT.symm)) goS goT
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append guard call) expansion) headers) xorTrace) tail

end Crypto.AES128CTR.X86_64
