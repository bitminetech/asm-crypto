import Proofs.BlsG1InSubgroup.X86Scope

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents wrapper_events_append)
open Crypto.BlsG1Double.Standard.X86_64 (testWord fold_effect)

set_option maxRecDepth 16000

theorem one_access (a : Authority) (write : Bool) (address : Val) (count : Nat)
    (rights : ∀ j < count, canonical (address + BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (address + BitVec.ofNat 64 j) else a.readable (address + BitVec.ofNat 64 j))) :
    ∀ access ∈ ([⟨write,address,count⟩] : List DataAccess), ∀ p, DataByte access p →
      canonical p = true ∧ (if access.write then a.writable p else a.readable p) := by
  intro access hit p inside
  obtain rfl := List.mem_singleton.mp hit
  obtain ⟨j, range, rfl⟩ := inside
  exact rights j range

private theorem scan_data (a : Authority) (s : Cpu) (n : Nat) (live : s.ms = none)
    (read : ∀ j < 8*n, canonical (s.regs.get .rcx + BitVec.ofNat 64 j) = true ∧
      a.readable (s.regs.get .rcx + BitVec.ofNat 64 j)) :
    DataGrants a (List.replicate n testWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, data_grants_append]
    refine ⟨⟨⟨_, rfl, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
    · have grant := one_access a false (s.regs.get .rcx) 8 (fun j small => read j (by omega))
      simpa [Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes] using grant
    apply ih _ (by rw [fold_effect s live]; exact live)
    intro j fit
    have address : (execute testWord s).regs.get .rcx = s.regs.get .rcx + 8#64 := by
      rw [fold_effect s live, Regs.get_set_same]
    rw [address, show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read (8+j) (by omega)

theorem Probe.data (p : Probe) (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ j < 48, canonical (s.regs.get p.source + p.offset + BitVec.ofNat 64 j) = true ∧
      a.readable (s.regs.get p.source + p.offset + BitVec.ofNat 64 j)) :
    DataGrants a p.code s := by
  rw [Probe.code, data_grants_append]
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
  apply scan_data _ _ 6 (by rw [p.head_effect s live]; exact live)
  intro j inside
  rw [p.head_effect s live, Regs.get_set_ne _ .rax .rcx _ (by decide), Regs.get_set_same]
  exact read j inside

private theorem word_observed (q : Cpu) (live : q.ms = none) :
    wrapperEvents testWord q =
      [(q.rip, testWord[0]!, [⟨false, q.regs.get .rcx,8⟩]), (q.rip+3#64,testWord[1]!,[])] := by
  simp [wrapperEvents, testWord, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩ q).rip = q.rip+3#64
  rw [step_or_reg_op (s := q) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live q from live) rfl]

private theorem scan_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) (n : Nat) :
    wrapperEvents (List.replicate n testWord).flatten s = wrapperEvents (List.replicate n testWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have word : wrapperEvents testWord s = wrapperEvents testWord t := by
      rw [word_observed s ls, word_observed t lt, pc, address]
    simp only [List.replicate_succ, List.flatten_cons, wrapper_events_append, word]
    have x := fold_effect s ls
    have y := fold_effect t lt
    rw [ih (s := execute testWord s) (t := execute testWord t) (by rw [x,y,pc])
      (by rw [x,y,Regs.get_set_same,Regs.get_set_same,address])
      (by rw [x]; exact ls) (by rw [y]; exact lt)]

theorem Probe.public_events (p : Probe) {s t : Cpu} (pc : s.rip = t.rip)
    (address : s.regs.get p.source = t.regs.get p.source) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents p.code s = wrapperEvents p.code t := by
  have lead (q : Cpu) (live : q.ms = none) :
      wrapperEvents p.head q = [(q.rip,p.head[0]!,[]),(q.rip + BitVec.ofNat 64 p.width,p.head[1]!,[])] := by
    simp [Probe.head,wrapperEvents,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,step,Cpu.stopped,Op.lockIllegal,live,Cpu.setReg,Cpu.setRip,fromReg]
  rw [Probe.code, wrapper_events_append, wrapper_events_append, lead s ls, lead t lt, pc]
  have headS := p.head_effect s ls
  have headT := p.head_effect t lt
  rw [scan_public (s := execute p.head s) (t := execute p.head t)
    (by rw [headS, headT, pc])
    (by rw [headS, headT, Regs.get_set_ne _ .rax .rcx _ (by decide),
      Regs.get_set_ne _ .rax .rcx _ (by decide), Regs.get_set_same, Regs.get_set_same, address])
    (by rw [headS]; exact ls) (by rw [headT]; exact lt) 6]

#print axioms Probe.data
#print axioms Probe.public_events

end Crypto.BlsG1InSubgroup.X86_64
