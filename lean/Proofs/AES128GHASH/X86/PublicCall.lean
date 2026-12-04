import Proofs.AES128GHASH.X86.PublicBody

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

private theorem enter_check : checkFragment 0 frameEnter = true := by decide +kernel
private theorem return_check : checkFragment 0xe6 frameReturn = true := by decide +kernel
private theorem load_check : checkFragment 0xe loadState = true := by decide +kernel
private theorem store_check : checkFragment 0xd8 storeState = true := by decide +kernel
private theorem gate_check : checkFragment 0x2b emptyGate = true := by decide +kernel

private structure Opened {base : Val} (c : Invocation base) : Prop where
  pc : (openCall c.cpu).rip = base + 0x2b#64
  live : (openCall c.cpu).ms = none
  direction : (openCall c.cpu).flags.df = false
  source : (openCall c.cpu).regs.get .rdx = c.cpu.regs.get .rdx
  length : count (openCall c.cpu) = count c.cpu
  stack : (openCall c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 72#64
  output : (openCall c.cpu).regs.get .rbp = c.cpu.regs.get .rdi
  apart : ∀ i < (count (openCall c.cpu)).toNat,
    16 ≤ ((openCall c.cpu).regs.get .rdx + BitVec.ofNat 64 i - (openCall c.cpu).regs.get .rsp).toNat

attribute [local irreducible] execute runBody runCall

private theorem opened {base : Val} (c : Invocation base) : Opened c := by
  let s := c.cpu
  let f := execute frameEnter s
  have stack := frame_open s c.live
  have load := load_state_effect f stack.2.2.2.1
  have pc : (openCall s).rip = base + 0x2b#64 := by
    rw [show (openCall s).rip = _ from load.pc, show f.rip = _ from stack.2.1, c.entry, BitVec.add_assoc]
    rfl
  have src : (openCall s).regs.get .rdx = s.regs.get .rdx :=
    (load.kept .rdx (by simp)).trans (stack.2.2.2.2.2 .rdx (by decide))
  have len : count (openCall s) = count s :=
    (load.kept .rcx (by simp)).trans (stack.2.2.2.2.2 .rcx (by decide))
  have sp : (openCall s).regs.get .rsp = s.regs.get .rsp - 72#64 :=
    (load.kept .rsp (by simp)).trans stack.1
  have y : (openCall s).regs.get .rbp = s.regs.get .rdi :=
    load.remembered.trans (stack.2.2.2.2.2 .rdi (by decide))
  refine ⟨pc, load.live, load.direction.trans (stack.2.2.2.2.1.trans c.direction), src, len, sp, y, ?_⟩
  intro i within
  rw [src, sp]
  rw [len] at within
  exact Nat.le_trans (by decide) (source_apart c i within)

private theorem open_public {base : Val} (c d : Invocation base)
    {left right : List Event} (same : PublicArguments c.cpu d.cpu)
    (l : Replay base c.authority c.cpu (frameEnter ++ loadState) left (execute (frameEnter ++ loadState) c.cpu))
    (r : Replay base d.authority d.cpu (frameEnter ++ loadState) right (execute (frameEnter ++ loadState) d.cpu)) :
    left = right := by
  obtain ⟨_, _, joinS, enterS, loadS⟩ := l.split (front := frameEnter) (back := loadState)
  obtain ⟨_, _, joinT, enterT, loadT⟩ := r.split (front := frameEnter) (back := loadState)
  have entryData : dataTrace frameEnter c.cpu = dataTrace frameEnter d.cpu := by
    rw [frame_enter_trace _ c.live, frame_enter_trace _ d.live, same.stack]
  have sameEnter := fragment_public enter_check (c.entry.trans d.entry.symm) entryData enterS enterT
  have fS := frame_open c.cpu c.live
  have fT := frame_open d.cpu d.live
  have loadPC : (execute frameEnter c.cpu).rip = (execute frameEnter d.cpu).rip := by
    rw [fS.2.1, fT.2.1, c.entry, d.entry]
  have getS (r : GPR) (different : r ≠ .rsp) := fS.2.2.2.2.2 r different
  have getT (r : GPR) (different : r ≠ .rsp) := fT.2.2.2.2.2 r different
  have loadData : dataTrace loadState (execute frameEnter c.cpu) = dataTrace loadState (execute frameEnter d.cpu) := by
    rw [load_state_trace _ fS.2.2.2.1, load_state_trace _ fT.2.2.2.1,
      getS .rdi (by decide), getS .rsi (by decide), getT .rdi (by decide), getT .rsi (by decide),
      same.state, same.key]
  have sameLoad := fragment_public load_check loadPC loadData loadS loadT
  rw [joinS, joinT, sameEnter, sameLoad]

private structure Finishing {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 0x2b#64
  live : s.ms = none
  empty : count s = 0#64
  output : s.regs.get .rbp = c.cpu.regs.get .rdi
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 72#64

private theorem finished {base : Val} (c : Invocation base) :
    Finishing c (runBody (openCall c.cpu)) := by
  have info := opened c
  have body := run_body_effect info.pc c.targets info.live info.direction info.apart
  exact ⟨body.pc.trans info.pc, body.live, body.count,
    (body.regs .rbp (by simp [loopRegs])).trans info.output,
    (body.regs .rsp (by simp [loopRegs])).trans info.stack⟩

private theorem finish_public {base : Val} (c d : Invocation base) {s t outS outT : Cpu} {left right : List Event}
    (same : PublicArguments c.cpu d.cpu) (infoS : Finishing c s) (infoT : Finishing d t)
    (l : Replay base c.authority s finishCode left outS)
    (r : Replay base d.authority t finishCode right outT) : left = right := by
  obtain ⟨_, _, joinS, gateS, afterS⟩ := l.split (front := emptyGate) (back := storeState ++ frameReturn)
  obtain ⟨_, _, joinT, gateT, afterT⟩ := r.split (front := emptyGate) (back := storeState ++ frameReturn)
  obtain ⟨_, _, finishS, storeS, retS⟩ := afterS.split (front := storeState) (back := frameReturn)
  obtain ⟨_, _, finishT, storeT, retT⟩ := afterT.split (front := storeState) (back := frameReturn)
  have sameGate := fragment_public gate_check (infoS.pc.trans infoT.pc.symm) rfl gateS gateT
  obtain ⟨gPcS, gS⟩ := gate_empty_case infoS.pc c.targets infoS.live infoS.empty
  obtain ⟨gPcT, gT⟩ := gate_empty_case infoT.pc d.targets infoT.live infoT.empty
  have ySame : s.regs.get .rbp = t.regs.get .rbp := infoS.output.trans (same.state.trans infoT.output.symm)
  have storeData : dataTrace storeState (execute emptyGate s) = dataTrace storeState (execute emptyGate t) := by
    rw [store_state_trace _ gS.live, store_state_trace _ gT.live, gS.regs, gT.regs, ySame]
  have sameStore := fragment_public store_check (gPcS.trans gPcT.symm) storeData storeS storeT
  have eS := store_state_effect (execute emptyGate s) gS.live
  have eT := store_state_effect (execute emptyGate t) gT.live
  have matchPc : (execute storeState (execute emptyGate s)).rip = (execute storeState (execute emptyGate t)).rip := by
    rw [eS.pc, eT.pc, gPcS, gPcT]
  have keepS : (execute storeState (execute emptyGate s)).regs.get .rsp = s.regs.get .rsp := by
    rw [eS.kept .rsp (by decide) (by decide), gS.regs]
  have keepT : (execute storeState (execute emptyGate t)).regs.get .rsp = t.regs.get .rsp := by
    rw [eT.kept .rsp (by decide) (by decide), gT.regs]
  have retData : dataTrace frameReturn (execute storeState (execute emptyGate s)) =
      dataTrace frameReturn (execute storeState (execute emptyGate t)) := by
    rw [frame_return_trace _ eS.live, frame_return_trace _ eT.live, keepS, keepT, infoS.stack, infoT.stack, same.stack]
  have sameReturn := fragment_public return_check matchPc retData retS retT
  rw [joinS, joinT, finishS, finishT, sameGate, sameStore, sameReturn]

set_option maxRecDepth 8192 in
theorem call_public {base : Val} (c d : Invocation base) {left right : List Event}
    (same : PublicArguments c.cpu d.cpu)
    (l : Replay base c.authority c.cpu (callCode (count c.cpu).toNat) left (runCall c.cpu))
    (r : Replay base d.authority d.cpu (callCode (count d.cpu).toNat) right (runCall d.cpu)) : left = right := by
  obtain ⟨_, _, joinS, openS, afterS⟩ := l.split (front := frameEnter ++ loadState) (back := bodyCode (count c.cpu).toNat ++ finishCode)
  obtain ⟨_, _, joinT, openT, afterT⟩ := r.split (front := frameEnter ++ loadState) (back := bodyCode (count d.cpu).toNat ++ finishCode)
  have sameOpen := open_public c d same openS openT
  rw [execute_append_public] at afterS afterT
  change Replay _ _ (openCall _) _ _ _ at afterS afterT
  obtain ⟨_, _, bodyS, computeS, endS⟩ := afterS.split (front := bodyCode (count c.cpu).toNat) (back := finishCode)
  obtain ⟨_, _, bodyT, computeT, endT⟩ := afterT.split (front := bodyCode (count d.cpu).toNat) (back := finishCode)
  have fS := opened c
  have fT := opened d
  have sameBody : PublicBody (openCall c.cpu) (openCall d.cpu) :=
    ⟨fS.source.trans (same.source.trans fT.source.symm),
      fS.length.trans (same.length.trans fT.length.symm), by rw [fS.stack, fT.stack, same.stack]⟩
  rw [← fS.length] at computeS
  rw [← fT.length] at computeT
  have sameCompute := body_public fS.pc fT.pc c.targets fS.live fT.live fS.direction fT.direction
    sameBody fS.apart computeS computeT
  rw [← fS.length, execute_body_code] at endS
  rw [← fT.length, execute_body_code] at endT
  have sameFinish := finish_public c d same (finished c) (finished d) endS endT
  rw [joinS, joinT, bodyS, bodyT, sameOpen, sameCompute, sameFinish]

#print axioms call_public
end AES128GHASH.X86_64
