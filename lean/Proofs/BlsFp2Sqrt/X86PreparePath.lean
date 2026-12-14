import Proofs.BlsFp2Sqrt.X86CallPath
import Proofs.HMACSHA256.X86Ranges

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses PermittedAccesses)

def setupShape (i : Instr) : Bool :=
  match i.op with
  | .lea .q _ ea => !ea.lock
  | .mov .q (.reg _ false) (.reg _ false) => true
  | _ => false

theorem setup_effect (i : Instr) (s : Cpu) (good : setupShape i = true)
    (live : s.ms = none) :
    wrapperObserves s i = some [] ∧ (step i s).ms = none ∧ (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  obtain ⟨op,n⟩ := i
  change setupShape ⟨op,n⟩ = true at good
  unfold setupShape at good
  split at good
  · rename_i dst ea same
    change op = _ at same
    subst op
    have unlocked : ea.lock = false := by cases h : ea.lock <;> simp [h] at good ⊢
    simp [wrapperObserves, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip]
  · rename_i dst src same
    change op = _ at same
    subst op
    simp [wrapperObserves, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  · contradiction

def setupTrace (pc : Val) (ops : List Instr) : List Event :=
  staticEvents pc ops (List.replicate ops.length [])

theorem setup_trace_length (pc : Val) (ops : List Instr) : (setupTrace pc ops).length = ops.length := by
  induction ops generalizing pc with
  | nil => rfl
  | cons i tail ih =>
    change (setupTrace (pc+BitVec.ofNat 64 i.len) tail).length+1 = tail.length+1
    rw [ih]

theorem setup_allowed {base : Val} (c : Invocation base) {off : Nat} {s : Cpu} {ops : List Instr}
    (shape : ops.all setupShape = true) (endAt : off + (ops.map Instr.len).sum ≤ byteLength instructionBytes)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none) :
    AllowedPacket base c.authority off ops s (setupTrace s.rip ops) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨rfl, rfl⟩
  | cons i tail ih =>
    have facts := setup_effect i s (List.all_eq_true.mp shape i List.mem_cons_self) live
    have nextPc : (step i s).rip = base + BitVec.ofNat 64 (off+i.len) := by
      rw [facts.2.2, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have rest : tail.all setupShape = true := List.all_eq_true.mpr
      (fun inst h => List.all_eq_true.mp shape inst (List.mem_cons_of_mem i h))
    have span : off + i.len + (tail.map Instr.len).sum ≤ byteLength instructionBytes := by
      simp only [List.map_cons, List.sum_cons] at endAt
      omega
    have permissions : PermittedAccesses c.authority s i [] :=
      ⟨fetch_rights c pc (by omega), fun _ h => by simp at h⟩
    have shapeTrace : setupTrace s.rip (i::tail) =
        (s.rip, i, []) :: setupTrace (step i s).rip tail := by
      rw [facts.2.2]
      rfl
    exact ⟨[], _, pc, live, facts.1, permissions, shapeTrace, ih rest span nextPc facts.2.1⟩

theorem take_packet {off : Nat} {a b : List Instr} (all : CodePacket off (a++b)) : CodePacket off a := by
  induction a generalizing off with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨known, bound, member, suffix⟩ := all
    exact ⟨known, bound, member, ih suffix⟩

set_option maxRecDepth 18000 in
private theorem checked_setup (i : Site) :
    (site i).prepare.all setupShape = true ∧
      (site i).start + ((site i).prepare.map Instr.len).sum ≤ byteLength instructionBytes := by
  fin_cases i <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel

def callTrace (i : Site) (s : Cpu) : List Event :=
  setupTrace s.rip (site i).prepare ++
    [((arguments i s).rip, (site i).call, [callAccess (arguments i s)])]

theorem call_trace_bound (i : Site) (s : Cpu) : (callTrace i s).length ≤ 10 := by
  rw [callTrace,List.length_append,setup_trace_length]
  change (site i).prepare.length+1 ≤ 10
  fin_cases i <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel

theorem call_trace_public {base : Val} {c d : Invocation base} (pub : SamePublic c d) (i : Site)
    {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pcS : s.rip = base + BitVec.ofNat 64 (site i).start)
    (pcT : t.rip = base + BitVec.ofNat 64 (site i).start)
    (sP : Pointers c s) (tP : Pointers d t) :
    callTrace i s = callTrace i t := by
  have sEffect := prepare_effect i s base liveS pcS
  have tEffect := prepare_effect i t base liveT pcT
  have sameSP : (arguments i s).regs.get .rsp = (arguments i t).regs.get .rsp := by
    rw [sEffect.registers, tEffect.registers]
    simp (config := {decide := true}) only [Regs.get_set_ne, sP.work, tP.work, work_address, pub.stack]
  unfold callTrace callAccess
  rw [pcS, pcT, sEffect.pc, tEffect.pc, sameSP]

theorem prepare_run {base : Val} (c : Invocation base) (i : Site) {s : Cpu}
    (image : loaded instructionBytes base s) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (site i).start)
    (pointers : Pointers c s) :
    LinkedReplay (family base) c.authority s
      (callTrace i s) (entered i s) := by
  have checked := checked_setup i
  have front := wrapper_run c (take_packet (call_packet i)) image (setup_allowed c checked.1 checked.2 pc live)
  have prep := prepare_effect i s base live pc
  have stack : (arguments i s).regs.get .rsp = (workArea c.cpu).base := by
    rw [prep.registers]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using pointers.work
  exact front.append (direct_call c i (front.keeps_code (wrapper_rights c) image) prep.live prep.pc stack)

end Crypto.BlsFp2Sqrt.X86_64
