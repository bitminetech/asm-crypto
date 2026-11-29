import Proofs.Keccak256.X86PublicStages
import Proofs.Keccak256.X86ExitGrants

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses returnCode storeWord storeSteps)

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

structure SamePublicCall (s t : Cpu) (m n : Crypto.Reference.ByteList) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  offset : m.offset = n.offset
  count : m.bytes.size = n.bytes.size

private theorem zero_setup_data (cpu : Cpu) : dataTrace zeroSetup cpu = [] := by
  simp only [zeroSetup, dataTrace, localAccesses, dataAccesses, operandAccess, Option.getD_some, List.nil_append]

set_option maxRecDepth 4096 in
private theorem initial_public {base : Val} (s t : Cpu) (m n : Crypto.Reference.ByteList)
    (left : CallEntry base s m) (right : CallEntry base t n) (publicInputs : SamePublicCall s t m n) :
    observations initializeCode s = observations initializeCode t := by
  obtain ⟨_, _, _, l⟩ := initialize_call s m left
  obtain ⟨_, _, _, r⟩ := initialize_call t n right
  obtain ⟨stackS, pcS, liveS, _, inputS⟩ := prologue_registers s .rdi (by decide)
  obtain ⟨stackT, pcT, liveT, _, inputT⟩ := prologue_registers t .rdi (by decide)
  have frame : frameBase s = frameBase t := by simp only [frameBase, publicInputs.stack]
  have es := prologue_effect s left.live
  have et := prologue_effect t right.live
  have eLiveS : (runRoundCode prologue s).ms = none := by rw [es, liveS, left.live]
  have eLiveT : (runRoundCode prologue t).ms = none := by rw [et, liveT, right.live]
  have pro := linear_observations prologue s t (by decide +kernel) (left.ip.trans right.ip.symm) eLiveS eLiveT
    (by rw [prologue_data _ left.live, prologue_data _ right.live, frame])
  let a := runRoundCode header (entered s)
  let b := runRoundCode header (entered t)
  have aLive : a.ms = none := run_live_before zeroSetup a l.live
  have bLive : b.ms = none := run_live_before zeroSetup b r.live
  have entryPC : (entered s).rip = (entered t).rip := by rw [pcS, pcT, left.ip, right.ip]
  have here := linear_observations header (entered s) (entered t) (by decide +kernel) entryPC aLive bLive
    (by rw [header_data _ (liveS.trans left.live), header_data _ (liveT.trans right.live),
          stackS, stackT, inputS, inputT, publicInputs.stack, publicInputs.input])
  have headerPC : a.rip = b.rip := by
    change (runRoundCode header (entered s)).rip = (runRoundCode header (entered t)).rip
    rw [linear_end_pc header (entered s) (by decide +kernel) aLive,
      linear_end_pc header (entered t) (by decide +kernel) bLive, entryPC]
  have zero := linear_observations zeroSetup a b (by decide +kernel) headerPC l.live r.live
    ((zero_setup_data a).trans (zero_setup_data b).symm)
  have zeroPC : (zeroStarted s).rip = (zeroStarted t).rip := by
    change (runRoundCode zeroSetup a).rip = (runRoundCode zeroSetup b).rip
    rw [linear_end_pc zeroSetup a (by decide +kernel) l.live, linear_end_pc zeroSetup b (by decide +kernel) r.live, headerPC]
  have cleared := zeros_public (zeroStarted s) (zeroStarted t) 25 26 (by decide) (by decide)
    l.live r.live l.df r.df l.count r.count l.value r.value zeroPC (l.address.trans (frame.trans r.address.symm))
  have started (cpu : Cpu) : runRoundCode zeroSetup (runRoundCode header (entered cpu)) = zeroStarted cpu := rfl
  dsimp only [a, b] at zero
  simp only [initializeCode, observations_append, run_append, es, et, started, pro, here, zero, cleared]

private theorem output_copy_public (s t : Cpu) (sLive : s.ms = none) (tLive : t.ms = none)
    (sa : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (s.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - s.regs.get .rdi).toNat)
    (ta : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (t.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - t.regs.get .rdi).toNat)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : s.regs.get .rdi = t.regs.get .rdi)
    (n : Nat) (within : n ≤ 4) : observations (copyOutput n) s = observations (copyOutput n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := runRoundCode (copyOutput n) s
    let b := runRoundCode (copyOutput n) t
    have l := copy_output s sLive sa n (by omega)
    have r := copy_output t tLive ta n (by omega)
    have afterL := copy_output s sLive sa (n + 1) within
    have afterR := copy_output t tLive ta (n + 1) within
    have aLive : (runRoundCode (outputWord n) a).ms = none := by simpa only [copyOutput, run_append] using afterL.live
    have bLive : (runRoundCode (outputWord n) b).ms = none := by simpa only [copyOutput, run_append] using afterR.live
    have data : dataTrace (outputWord n) a = dataTrace (outputWord n) b := by
      dsimp only [a, b]
      rw [output_word_data _ _ l.live, output_word_data _ _ r.live, l.stack, r.stack, l.output, r.output, stack, dest]
    have code : linearPrefix (outputWord n) = true := by by_cases hn : n = 0 <;> simp [outputWord, hn, linearPrefix, sequential, fixedOperands]
    have ip : a.rip = b.rip := by dsimp only [a, b]; rw [l.pc, r.pc, pc]
    have step := linear_observations (outputWord n) a b code ip aLive bLive data
    dsimp only [a, b] at step
    rw [copyOutput, observations_append, observations_append, ih (by omega), step]

private theorem output_select_data (s : Cpu) :
    dataTrace [selectOutput] s = [⟨false, wordAddress (s.regs.get .rsp) 53, 8⟩] := by
  simp [selectOutput, dataTrace, localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, wordAddress]

private theorem output_select_effect (s : Cpu) (live : s.ms = none) :
    let out := X86.step selectOutput s
    out.rip = s.rip + 8#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp + 424#64) := by
  simp (config := { decide := true }) [selectOutput, load_reg, live, Regs.get_set_ne]

private theorem run_one (i : Instr) (cpu : Cpu) : runRoundCode [i] cpu = X86.step i cpu := rfl

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
private theorem exit_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none)
    (left : (runRoundCode exitCode s).ms = none) (right : (runRoundCode exitCode t).ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (dest : s.mem.readSize .q (s.regs.get .rsp + 424#64) = t.mem.readSize .q (t.regs.get .rsp + 424#64))
    (sa : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (s.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - s.mem.readSize .q (s.regs.get .rsp + 424#64)).toNat)
    (ta : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (t.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - t.mem.readSize .q (t.regs.get .rsp + 424#64)).toNat) :
    observations exitCode s = observations exitCode t := by
  let a := X86.step selectOutput s
  let b := X86.step selectOutput t
  obtain ⟨aPC, aLive, aStack, aDest⟩ := output_select_effect s sl
  obtain ⟨bPC, bLive, bStack, bDest⟩ := output_select_effect t tl
  have first := linear_observations [selectOutput] s t (by decide +kernel) pc
    (by simpa only [run_one] using aLive) (by simpa only [run_one] using bLive)
    (by rw [output_select_data, output_select_data, stack])
  have apartA : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (a.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - a.regs.get .rdi).toNat := by
    rw [aStack, aDest]
    exact sa
  have apartB : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (b.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - b.regs.get .rdi).toNat := by
    rw [bStack, bDest]
    exact ta
  have abPC := aPC.trans ((congrArg (· + 8#64) pc).trans bPC.symm)
  have copied := output_copy_public a b aLive bLive apartA apartB abPC
    (aStack.trans (stack.trans bStack.symm)) (aDest.trans (dest.trans bDest.symm)) 4 (by decide)
  let a' := runRoundCode (copyOutput 4) a
  let b' := runRoundCode (copyOutput 4) b
  have l := copy_output a aLive apartA 4 (by decide)
  have r := copy_output b bLive apartB 4 (by decide)
  have ss : X86.step success a' = {a' with regs := a'.regs.set .rax 0#64, rip := a'.rip + 5#64} := by
    rw [success, X86.step_mov_reg_imm .d .rax 0#64 l.live]
    rfl
  have st : X86.step success b' = {b' with regs := b'.regs.set .rax 0#64, rip := b'.rip + 5#64} := by
    rw [success, X86.step_mov_reg_imm .d .rax 0#64 r.live]
    rfl
  have cp : a'.rip = b'.rip := by dsimp only [a', b']; rw [l.pc, r.pc, abPC]
  have sLive : (X86.step success a').ms = none := by rw [ss]; exact l.live
  have tLive : (X86.step success b').ms = none := by rw [st]; exact r.live
  have status := linear_observations [success] a' b' (by decide +kernel) cp
    (by simpa only [run_one] using sLive) (by simpa only [run_one] using tLive) rfl
  have sl' : (runRoundCode (returnCode 440#64 7) (X86.step success a')).ms = none := by
    simpa only [exitCode, outputCode, run_append, run_one] using left
  have tl' : (runRoundCode (returnCode 440#64 7) (X86.step success b')).ms = none := by
    simpa only [exitCode, outputCode, run_append, run_one] using right
  have restoredPC : (X86.step success a').rip = (X86.step success b').rip := by rw [ss, st]; exact congrArg (· + 5#64) cp
  have preservedSP : (X86.step success a').regs.get .rsp = (X86.step success b').regs.get .rsp := by
    rw [ss, st]
    dsimp only [a', b']
    simp (config := { decide := true }) [Regs.get_set_ne, l.stack, r.stack]
    exact aStack.trans (stack.trans bStack.symm)
  have endTrace := linear_observations (returnCode 440#64 7) (X86.step success a') (X86.step success b')
    (by decide +kernel) restoredPC sl' tl' (by rw [return_data _ sLive, return_data _ tLive, preservedSP])
  dsimp only [a, b, a', b'] at copied status endTrace
  simp only [exitCode, outputCode, observations_append, run_append, run_one, first, copied, status, endTrace]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem call_public {base : Val} {code : List Instr} (identified : roundCode = some code)
    (s t : Cpu) (m n : Crypto.Reference.ByteList) (left : CallEntry base s m) (right : CallEntry base t n)
    (publicInputs : SamePublicCall s t m n)
    (leftApart : ∀ i < 496, 32 ≤ (frameBase s + BitVec.ofNat 64 i - s.regs.get .rsi).toNat)
    (rightApart : ∀ i < 496, 32 ≤ (frameBase t + BitVec.ofNat 64 i - t.regs.get .rsi).toNat)
    (leftReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (rightReturn : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true) :
    observations (callCode code m.bytes) s = observations (callCode code n.bytes) t := by
  have frame : frameBase s = frameBase t := by simp only [frameBase, publicInputs.stack]
  have source : payloadStart s m = payloadStart t n := by simp only [payloadStart, publicInputs.input, publicInputs.offset]
  have first := initial_public s t m n left right publicInputs
  obtain ⟨startS, _, _, _⟩ := initialize_call s m left
  obtain ⟨startRaw, _, _, _⟩ := initialize_call t n right
  have startT : FullBlockEntry base (frameBase s) (payloadStart s m) (s.regs.get .rsi)
      n.bytes (runRoundCode initializeCode t) 0 := by
    rw [frame, source, publicInputs.output]
    exact startRaw
  let blocks := m.bytes.size / RATE_256
  have blocksT : n.bytes.size / RATE_256 = blocks := by simp only [blocks, publicInputs.count]
  have middle := full_blocks_public identified _ _ m.bytes n.bytes publicInputs.count left.fits right.fits
    blocks (Nat.le_refl _) startS startT
  let midS := runRoundCode (fullBlocksCode code blocks) (runRoundCode initializeCode s)
  let midT := runRoundCode (fullBlocksCode code blocks) (runRoundCode initializeCode t)
  obtain ⟨moreS, _, _⟩ := run_full_blocks identified _ m.bytes left.fits startS blocks (Nat.le_refl _)
  obtain ⟨moreRaw, _, _⟩ := run_full_blocks identified _ n.bytes right.fits startT
    (n.bytes.size / RATE_256) (Nat.le_refl _)
  have moreT : FullBlockEntry base (frameBase s) (payloadStart s m) (s.regs.get .rsi) n.bytes midT
      (n.bytes.size / RATE_256) := by
    unfold midT
    rw [← blocksT]
    exact moreRaw
  have final := final_public identified midS midT m.bytes n.bytes publicInputs.count moreS moreT
  let exitS := runRoundCode (finalBlockCode code (m.bytes.size % RATE_256)) midS
  let exitT := runRoundCode (finalBlockCode code (n.bytes.size % RATE_256)) midT
  obtain ⟨pcS, sl, _, spS, destS, _, _, _, _⟩ := run_final identified midS m.bytes moreS
  obtain ⟨pcT, tl, _, spT, destT, _, _, _, _⟩ := run_final identified midT n.bytes moreT
  have leftExit : (runRoundCode exitCode exitS).ms = none := by
    obtain ⟨_, _, _, live, _⟩ := decoded_call_matches identified s m left leftApart leftReturn
    simpa only [callCode, run_append] using live
  have rightExit : (runRoundCode exitCode exitT).ms = none := by
    obtain ⟨_, _, _, live, _⟩ := decoded_call_matches identified t n right rightApart rightReturn
    unfold exitT midT
    rw [← blocksT]
    simpa only [callCode, run_append] using live
  have sepS : ∀ i : Fin 4, ∀ k : Fin 8, 32 ≤
      (wordAddress (exitS.regs.get .rsp) i.val + BitVec.ofNat 64 k.val -
        exitS.mem.readSize .q (exitS.regs.get .rsp + 424#64)).toNat := by
    intro i k
    rw [spS, destS, wordAddress_byte]
    exact leftApart _ (by have := i.isLt; have := k.isLt; omega)
  have sepT : ∀ i : Fin 4, ∀ k : Fin 8, 32 ≤
      (wordAddress (exitT.regs.get .rsp) i.val + BitVec.ofNat 64 k.val -
        exitT.mem.readSize .q (exitT.regs.get .rsp + 424#64)).toNat := by
    intro i k
    rw [spT, destT, frame, publicInputs.output, wordAddress_byte]
    exact rightApart _ (by have := i.isLt; have := k.isLt; omega)
  have ending := exit_public exitS exitT sl tl leftExit rightExit (pcS.trans pcT.symm) (spS.trans spT.symm)
    (by rw [spS, spT, destS, destT]) sepS sepT
  unfold midS midT at final
  unfold exitS exitT midS midT at ending
  simp only [callCode, observations_append, run_append, blocksT]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append first middle) final) ending

end Crypto.Keccak256.X86_64
