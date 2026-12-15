import Proofs.BlsFinalExponentiation.X86Guard

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2600000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ScalarLeaf)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state scalarShape)
open Crypto.HMACSHA256.X86_64 (saveRegister saveSlots)
open Crypto.AES128CTR.X86_64 (ctrAccesses ctr_scalar_accesses caller_enter_public caller_return_public)

private theorem scalar_observed (s : Cpu) (i : Instr) (scalar : ScalarLeaf i) :
    observed s i = ctrAccesses s i := by
  rw [ctr_scalar_accesses scalar]
  obtain ⟨op, len⟩ := i
  obtain ⟨shape, eq⟩ := scalar
  change op = shape.op at eq
  subst op
  cases shape <;> rfl

theorem scalar_bridge (ops : List Instr) (s : Cpu) (scalar : ∀ i ∈ ops, ScalarLeaf i) :
    observations ops s = Crypto.AES128CTR.X86_64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, Crypto.AES128CTR.X86_64.observations, scalar_observed s i (scalar i (by simp)),
      ih _ (fun j m => scalar j (by simp [m]))]

theorem all_scalar (ops : List Instr) (checked : ops.all (fun i => (scalarShape i.op).isSome) = true) :
    ∀ i ∈ ops, ScalarLeaf i := by
  intro i member
  obtain ⟨⟨form, valid⟩, _⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp checked i member)
  exact ⟨form, valid⟩

theorem grants_append (a : Authority) (front back : List Instr) (s : Cpu) :
    Grants a (front ++ back) s ↔ Grants a front s ∧ Grants a back (execute front s) := by
  induction front generalizing s with
  | nil => simp [Grants, execute]
  | cons i is ih => simp only [List.cons_append, Grants, ih, execute, List.foldl_cons, and_assoc]

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      X86.canonical p = true ∧ a.writable p) :
    Grants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change Grants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next


theorem test_trace (s : Cpu) (live : s.ms = none) :
    observations test s = [(s.rip, test[0]!, [⟨false,s.regs.get .rsi,8⟩]),
      (s.rip + 3#64,test[1]!,[]),(s.rip + 9#64,test[2]!,[])] := by
  have loaded : step ⟨.mov .q (.reg .rax) (.mem (fromReg .rsi 0)),3⟩ s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsi)),rip := s.rip + 3#64} := by
    simp [fromReg,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,
      Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,wellFormed2,Operand.isMem,Cpu.readMem]
  simp only [test,observations]
  rw [loaded,cmp_effect _ (by exact live)]
  simp [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Size.bytes,fromReg,Ea.addr,Ea.offset,BitVec.add_assoc]
  <;> rfl

variable [FeatureProfile] {base : Val}

theorem guard_grants (c : Invocation base) : Grants c.authority guardCode c.cpu := by
  rw [guardCode,grants_append,callerEnter,grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have bound : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stack c.cpu).base + BitVec.ofNat 64 (3616 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack,Crypto.HMACSHA256.stackRegion,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
      omega
    rw [address]
    exact c.writeExclusive _ (.inl (caller_region_contains_offset _ c.stackValid _ (by change _ < 3624; omega)))
  · change Grants c.authority test (execute (callerEnter 8#64 4) c.cpu)
    rw [caller_enter_execution _ _ _ c.live]
    let q := enteredCaller c.cpu 8#64 4
    have src : q.regs.get .rsi = c.cpu.regs.get .rsi := by
      rw [(entered_caller_state c.cpu 8#64 4).2.2.1]
      rfl
    refine ⟨⟨[⟨false,c.cpu.regs.get .rsi,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · change some ([⟨false,(fromReg .rsi 0).addr q (q.rip + 3#64),8⟩] : List DataAccess) = _
      simp [fromReg,Ea.addr,Ea.offset,src]
    · intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j, fits, rfl⟩ := hit
      exact c.readExclusive _ (.inr (.inr (caller_region_contains_offset _ c.valid.scratch j
        (Nat.lt_of_lt_of_le fits c.valid.header))))

theorem guard_run (c : Invocation base) :
    LinkedReplay (wrapperFamily c.cpu.rip) c.authority c.cpu (observations guardCode c.cpu) (guarded c.cpu) :=
  replay_exact (scalar_ready (off := 0) (ops := guardCode) (fragments hasADX).1
    (by simp) (guard_grants c) c.guard.live) c.placed

theorem guard_public (c d : Invocation base) (stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (ptr : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi) :
    observations guardCode c.cpu = observations guardCode d.cpu := by
  have pc := c.pc.trans d.pc.symm
  have scalar := all_scalar (callerEnter 8#64 4) (by decide +kernel)
  have enter : observations (callerEnter 8#64 4) c.cpu = observations (callerEnter 8#64 4) d.cpu :=
    (scalar_bridge _ _ scalar).trans ((caller_enter_public 8#64 4 pc stack c.live d.live).trans
      (scalar_bridge _ _ scalar).symm)
  obtain ⟨lc,pcC,regsC,_⟩ := entered_caller_state c.cpu 8#64 4
  obtain ⟨ld,pcD,regsD,_⟩ := entered_caller_state d.cpu 8#64 4
  rw [guardCode,observations_append,observations_append,enter,caller_enter_execution _ _ _ c.live,
    caller_enter_execution _ _ _ d.live,test_trace _ (lc.trans c.live),test_trace _ (ld.trans d.live),
    pcC,pcD,pc,regsC,regsD]
  simp (config := {decide := true}) only [Regs.get_set_ne,ptr]

end Crypto.BlsFinalExponentiation.X86_64
