import Proofs.X25519Invert.X86Value
import Proofs.X25519MulStandard.X86Trace

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents publicEvents_append pure_observe SamePublic serial_public SpanOutside SerialResult)
open Crypto.Poly1305.X86_64 (localAccesses move move_effect)

theorem CallSite.events_public (site : CallSite) {base : Val} {s t : Cpu}
    (pcS : s.rip = base + BitVec.ofNat 64 site.prepareOffset)
    (pcT : t.rip = base + BitVec.ofNat 64 site.prepareOffset)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (source : s.regs.get .r13 = t.regs.get .r13)
    (permitS : SpanOutside (s.regs.get .r13) (s.regs.get .rsp - 80#64))
    (permitT : SpanOutside (t.regs.get .r13) (t.regs.get .rsp - 80#64))
    (argsS : CalleeArgs site s) (argsT : CalleeArgs site t)
    (target : canonical (base + BitVec.ofNat 64 multiplyOffset) = true) :
    site.events s = site.events t := by
  obtain ⟨_, prepLiveS, _, regsS⟩ := site.prepare_effect s liveS
  obtain ⟨_, prepLiveT, _, regsT⟩ := site.prepare_effect t liveT
  have setup : publicEvents site.setup s = publicEvents site.setup t :=
    pure_observe
      (fun i hit u => by
        cases site <;> simp only [CallSite.setup, List.mem_cons, List.not_mem_nil, or_false] at hit <;>
          rcases hit with h | h | h <;> subst i <;> rfl)
      (by cases site <;> decide +kernel) (pcS.trans pcT.symm) prepLiveS prepLiveT
  have prepEq := (site.prepare_pc liveS pcS).trans (site.prepare_pc liveT pcT).symm
  have prepStack : (site.prepare s).regs.get .rsp = (site.prepare t).regs.get .rsp := by
    simp (config := {decide := true}) [regsS, regsT, Regs.get_set_ne, stack]
  have calleePC (u : Cpu) (pc : u.rip = base + BitVec.ofNat 64 site.prepareOffset) (live : u.ms = none) :
      (site.callee u).rip = base + BitVec.ofNat 64 multiplyOffset := by
    change (site.enter (site.prepare u)).rip = _
    rw [site.enter_effect (site.prepare_pc live pc) (site.prepare_effect u live).2.1 target]
  have same : SamePublic (site.callee s) (site.callee t) := by
    constructor
    · exact (calleePC s pcS liveS).trans (calleePC t pcT liveT).symm
    · rw [argsS.stack, argsT.stack, stack]
    · rw [argsS.right, argsT.right]
      cases site <;> simp only [CallSite.rightAddress, stack, source]
    · rw [argsS.left, argsT.left, stack]
    · rw [argsS.dst, argsT.dst, stack]
  have body := serial_public same argsS.live argsT.live (site.span argsS permitS).1 (site.span argsS permitS).2
    (site.span argsT permitT).1 (site.span argsT permitT).2
  unfold CallSite.events
  change publicEvents site.setup s ++ _ :: publicEvents mulProgram (site.callee s) =
    publicEvents site.setup t ++ _ :: publicEvents mulProgram (site.callee t)
  rw [setup, body, prepEq, prepStack]

theorem CallSite.product_position (site : CallSite) {s : Cpu} (live : s.ms = none)
    (args : CalleeArgs site s) (serial : SerialResult (site.callee s) (site.product s)) :
    (site.product s).rip = (site.prepare s).rip + 5#64 := by
  rw [serial.returns, args.writesLink, args.stack]
  exact Crypto.X86_64.read64_write64 _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem table_observations (s : Cpu) (i : Fin 255) (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    publicEvents tableCode s =
      [(s.rip, move .rax .r12, []), (s.rip + 3#64, selectLimb, []), (s.rip + 7#64, tableBase, []),
       (s.rip + 14#64, tableLoad, [⟨false, tableAddress s i.val, 8⟩]),
       (s.rip + 18#64, countMove, []), (s.rip + 21#64, shiftByCL, []),
       (s.rip + 24#64, testLowBit, []), (s.rip + 26#64, skipZero, [])] := by
  let first := step (move .rax .r12) s
  let second := step selectLimb first
  let ready := step tableBase second
  let loaded := step tableLoad ready
  let prepared := execute tablePrefix s
  let shifted := step shiftByCL prepared
  have f := move_effect s .rax .r12 live
  have l1 : first.ms = none := (congrArg Cpu.ms f).trans live
  obtain ⟨_, pc2, _, _, l2⟩ := select_limb_effect first l1
  have third := base_effect second l2
  have l3 : ready.ms = none := (congrArg Cpu.ms third).trans l2
  have got := load_effect ready l3
  have pc1 : first.rip = s.rip + 3#64 := congrArg Cpu.rip f
  have pc3 : ready.rip = s.rip + 14#64 := by
    rw [show ready.rip = second.rip + 7#64 from congrArg Cpu.rip third, show second.rip = _ from pc2, pc1]
    simp only [BitVec.add_assoc]
    rfl
  have pc4 : loaded.rip = s.rip + 18#64 := by
    rw [show loaded.rip = ready.rip + 4#64 from congrArg Cpu.rip got, pc3, BitVec.add_assoc]
    rfl
  obtain ⟨pc5, _, _, l5, _⟩ := table_prefix s i live index
  obtain ⟨_, pc6, l6, _⟩ := shift_data prepared l5
  obtain ⟨_, pc7, _, _⟩ := test_data shifted l6
  have address : ready.regs.get .rdx + ready.regs.get .rax * 8#64 = tableAddress s i.val :=
    table_prepare s i live index
  have loadData : localAccesses ready tableLoad = some [⟨false, tableAddress s i.val, 8⟩] := by
    simp [localAccesses, tableLoad, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, tableOperand, Ea.addr, Ea.offset, Scale.toVal, address]
  change [(s.rip, move .rax .r12, []), (first.rip, selectLimb, []), (second.rip, tableBase, []),
     (ready.rip, tableLoad, (localAccesses ready tableLoad).getD []), (loaded.rip, countMove, []),
     (prepared.rip, shiftByCL, []), (shifted.rip, testLowBit, []), ((step testLowBit shifted).rip, skipZero, [])] = _
  rw [pc1, show second.rip = first.rip + 4#64 from pc2, pc1, pc3, pc4,
    show (step testLowBit shifted).rip = shifted.rip + 2#64 from pc7,
    show shifted.rip = prepared.rip + 3#64 from pc6, show prepared.rip = _ from pc5,
    loadData]
  simp only [BitVec.add_assoc]
  rfl

theorem latch_observations (s : Cpu) (live : s.ms = none) :
    publicEvents latchCode s = [(s.rip, decrement, []), (s.rip + 4#64, continueRound, [])] := by
  change [(s.rip, decrement, []), ((step decrement s).rip, continueRound, [])] = _
  rw [decrement_effect s live]

end Crypto.X25519.Invert.X86_64
