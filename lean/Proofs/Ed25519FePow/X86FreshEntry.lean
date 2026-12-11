import Proofs.Ed25519FePow.X86FreshSnapshot
import Proofs.Ed25519FePow.ExponentWords

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append execute_append move storeImmediate store_immediate_effect)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView publicEvents publicEvents_append)
open Crypto.Ed25519.FePow (exponentLimb exponent_word_eq)
open Crypto.X86_64 (Event savedReg byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Base.ByteOrder (toLE)

private def oneWord (i : Nat) : Val := if i = 0 then 1#64 else 0#64
private def seedInstr (i : Nat) := storeImmediate .rsp (BitVec.ofNat 64 (32 + i*8)) (oneWord i) 9
private def seedCode (n : Nat) := (List.range n).map seedInstr
private def cursor : Instr := ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩
def initialized (s : Cpu) := execute (seedCode 4 ++ [cursor]) s

private structure Seeded {base : Val} (c : Call base) (s t : Cpu) (n : Nat) : Prop where
  grants : DataGrants c.auth (seedCode n) s
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (9*n)
  regs : t.regs = s.regs
  memory : t.mem = writes s.mem (s.regs.get .rsp + 32#64) oneWord n

private theorem seed_effect {base : Val} (c : Call base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = localStack c.cpu) (n : Nat) (bound : n ≤ 4) :
    Seeded c s (execute (seedCode n) s) n := by
  induction n with
  | zero => exact ⟨trivial, live, (BitVec.add_zero _).symm, rfl, rfl⟩
  | succ n ih =>
    let p := execute (seedCode n) s
    have h := ih (by omega)
    have split : seedCode (n + 1) = seedCode n ++ [seedInstr n] := by simp [seedCode, List.range_succ]
    have executeNext : execute (seedCode (n + 1)) s = step (seedInstr n) p := by
      rw [split, execute_append]
      rfl
    have pointer : p.regs.get .rsp + BitVec.ofNat 64 (32 + n*8) =
        (stackArea c.cpu).base + BitVec.ofNat 64 (112 + n*8) := by
      rw [h.regs, stack, localStack, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 80 + BitVec.ofNat 64 (32 + n*8)) = _
      rw [← BitVec.ofNat_add]
      congr 2 <;> omega
    have write : DataPermitted c.auth ⟨true, p.regs.get .rsp + BitVec.ofNat 64 (32 + n*8), 8⟩ := by
      rw [pointer]
      exact c.stackData true (112 + n*8) 8 (by omega)
    have grants : DataGrants c.auth (seedCode (n + 1)) s := by
      rw [split, data_grants_append]
      refine ⟨h.grants, ⟨[⟨true, p.regs.get .rsp + BitVec.ofNat 64 (32 + n*8), 8⟩], ?_, ?_⟩, trivial⟩
      · simp [seedInstr, storeImmediate, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
          Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]
        rfl
      · intro a inside
        obtain rfl := List.mem_singleton.mp inside
        exact write
    rw [executeNext, seedInstr, store_immediate_effect _ _ _ _ _ h.live]
    refine ⟨grants, h.live, ?_, h.regs, ?_⟩
    · rw [h.pc, BitVec.add_assoc]
      change s.rip + (BitVec.ofNat 64 (9*n) + BitVec.ofNat 64 9) = _
      rw [← BitVec.ofNat_add, Nat.mul_succ]
    · rw [h.memory, h.regs, writes, BitVec.add_assoc]
      change _ = (writes s.mem (s.regs.get .rsp + 32#64) oneWord n).writeSize .q
        (s.regs.get .rsp + (BitVec.ofNat 64 32 + BitVec.ofNat 64 (n*8))) (oneWord n)
      rw [← BitVec.ofNat_add]

structure Initialized (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = s.rip + 42#64
  regs : t.regs = s.regs.set .r12 254#64
  memory : t.mem = writes s.mem (s.regs.get .rsp + 32#64) oneWord 4

theorem initialization_observed {base : Val} (c : Call base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = localStack c.cpu) (pc : s.rip = base + 54#64)
    (text : Crypto.Poly1305.X86_64.loaded instructions base s) :
    LinkedReplay base c.auth s (publicEvents (seedCode 4 ++ [cursor]) s) (initialized s) ∧
      Initialized s (initialized s) := by
  let p := execute (seedCode 4) s
  have h := seed_effect c s live stack 4 (by decide)
  have out : initialized s = {p with regs := p.regs.set .r12 254#64, rip := p.rip + 6#64} := by
    rw [initialized, execute_append]
    change step cursor p = _
    rw [cursor, step_mov_reg_imm _ _ _ h.live]
    rfl
  have effects : Initialized s (initialized s) := by
    rw [out]
    refine ⟨h.live, ?_, ?_, h.memory⟩
    · rw [h.pc, BitVec.add_assoc]
      rfl
    · rw [h.regs]
  refine ⟨fragment_observed (off := 54) (ops := seedCode 4 ++ [cursor]) (by decide +kernel)
    pc text c.wrapperCode ?_ effects.live, effects⟩
  exact (data_grants_append _ _ _ _).mpr ⟨h.grants, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

theorem initialized_one (s t : Cpu) (h : Initialized s t) : accumulator t = toLE 32 1 := by
  have sp : t.regs.get .rsp = s.regs.get .rsp := by
    rw [h.regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rsp)]
  have each (i : Fin 4) :
      t.mem.readSize .q (s.regs.get .rsp + 32#64 + BitVec.ofNat 64 (8*i.val)) = oneWord i.val := by
    rw [byteView_read64, h.memory, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have digits : memoryWords t (s.regs.get .rsp + 32#64) =
      ⟨oneWord 0, oneWord 1, oneWord 2, oneWord 3⟩ := by
    unfold memoryWords
    congr 1
    · have a := each 0
      rw [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] at a
      exact a
    · exact each 1
    · exact each 2
    · exact each 3
  unfold accumulator fieldAt
  rw [sp, digits]
  decide +kernel

def entered (s : Cpu) := initialized (snapshot (exchanged (saved s)) 4)

def entryEvents (s : Cpu) : List Event :=
  let p := saved s
  let q := exchanged p
  let r := snapshot q 4
  ((publicEvents powerSave s ++ publicEvents exchangeCode p) ++ publicEvents (snapshotCode 4) q) ++
    publicEvents (seedCode 4 ++ [cursor]) r

structure EntryResult {base : Val} (c : Call base) (t : Cpu) : Prop where
  observed : LinkedReplay base c.auth c.cpu (entryEvents c.cpu) t
  start : RoundStart c 254 t
  output : t.regs.get .rbx = (outputArea c.cpu).base
  input : original t = fieldAt c.cpu (inputArea c.cpu).base
  one : accumulator t = toLE 32 1
  savedBytes : ∀ p : Val, 32 ≤ (p - localStack c.cpu).toNat → 32 ≤ (p - (localStack c.cpu + 32#64)).toNat →
    t.mem.read p = (saved c.cpu).mem.read p

theorem EntryResult.path {base : Val} {c : Call base} {s : Cpu} (h : EntryResult c s) :
    Path base c.auth c.cpu s := ⟨_, h.observed⟩

structure EntryFootprint {base : Val} (c : Call base) : Prop where
  copyLive : (exchanged (saved c.cpu)).ms = none
  copyPc : (exchanged (saved c.cpu)).rip = base + 20#64
  copySp : (exchanged (saved c.cpu)).regs.get .rsp = localStack c.cpu
  copyInput : (exchanged (saved c.cpu)).regs.get .rdi = (inputArea c.cpu).base
  seedLive : (snapshot (exchanged (saved c.cpu)) 4).ms = none
  seedPc : (snapshot (exchanged (saved c.cpu)) 4).rip = base + 54#64
  seedSp : (snapshot (exchanged (saved c.cpu)) 4).regs.get .rsp = localStack c.cpu

theorem exponent_word_at_entry {base : Val} (c : Call base) (j : Fin 4) :
    c.cpu.mem.readSize .q ((exponentArea c.cpu).base + BitVec.ofNat 64 (8*j.val)) =
      exponentWord (exponentValue c.cpu) j.val := by
  unfold exponentValue
  rw [exponent_word_eq]
  have bridge (s : Cpu) (p : Val) (i : Fin 4) :
      s.mem.readSize .q (p + BitVec.ofNat 64 (8*i.val)) = exponentLimb (memoryWords s p) i := by
    fin_cases i
    · exact congrArg (s.mem.readSize .q) (BitVec.add_zero p)
    · rfl
    · rfl
    · rfl
  exact bridge c.cpu _ j

set_option maxHeartbeats 1800000 in
theorem run_entry_observed {base : Val} (c : Call base) :
    EntryResult c (entered c.cpu) ∧ EntryFootprint c := by
  let s := saved c.cpu
  let p := exchanged s
  let q := snapshot p 4
  let t := entered c.cpu
  have h := prologue c
  have movePath := exchange_observed h
  have changed := exchanged_effect s h.live
  have sp : p.regs.get .rsp = localStack c.cpu := by
    change (exchanged s).regs.get .rsp = _
    rw [changed, Regs.get_set_ne _ _ _ _ (by decide : GPR.r13 ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp), h.regs, Regs.get_set_same]
  have ePtr : p.regs.get .r13 = (exponentArea c.cpu).base := by
    change (exchanged s).regs.get .r13 = _
    rw [changed, Regs.get_set_same, h.regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
    rfl
  have outPtr : p.regs.get .rbx = (outputArea c.cpu).base := by
    change (exchanged s).regs.get .rbx = _
    rw [changed, Regs.get_set_ne _ _ _ _ (by decide : GPR.r13 ≠ .rbx), Regs.get_set_same, h.regs,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)]
    rfl
  have inputPtr : p.regs.get .rdi = (inputArea c.cpu).base := by
    change (exchanged s).regs.get .rdi = _
    rw [changed, Regs.get_set_ne _ _ _ _ (by decide : GPR.r13 ≠ .rdi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi), h.regs,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
    rfl
  have nextPC : p.rip = base + 20#64 := by
    change (exchanged s).rip = _
    rw [changed, h.pc, BitVec.add_assoc]
    rfl
  have pLive : p.ms = none := (congrArg Cpu.ms changed).trans h.live
  have pMem : p.mem = s.mem := by
    change (exchanged s).mem = _
    rw [changed]
  have copy := snapshot_effect c p 4 (by decide) sp inputPtr pLive
  have front := h.observed.append movePath
  have copied := front.append (snapshot_observed c p nextPC
    ((show Path base c.auth c.cpu p from ⟨_, front⟩).keepsCode c.wrapperCode c.wrapper) copy)
  have qStack : q.regs.get .rsp = localStack c.cpu := (copy.registers .rsp (by decide)).trans sp
  have qPC : q.rip = base + 54#64 := by
    change (snapshot p 4).rip = _
    rw [copy.pc, nextPC, BitVec.add_assoc]
    rfl
  obtain ⟨init, f⟩ := initialization_observed c q copy.live qStack qPC
    ((show Path base c.auth c.cpu q from ⟨_, copied⟩).keepsCode c.wrapperCode c.wrapper)
  have trace : LinkedReplay base c.auth c.cpu (entryEvents c.cpu) t := copied.append init
  have path : Path base c.auth c.cpu t := ⟨_, trace⟩
  have frame : t.regs.get .rsp = localStack c.cpu := by
    change (initialized q).regs.get .rsp = _
    rw [f.regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rsp), qStack]
  have position : t.rip = base + 96#64 := by
    change (initialized q).rip = _
    rw [f.pc, qPC, BitVec.add_assoc]
    rfl
  have saved (addr : Val) (outsideInput : 32 ≤ (addr - localStack c.cpu).toNat)
      (outsideAcc : 32 ≤ (addr - (localStack c.cpu + 32#64)).toNat) :
      t.mem.read addr = s.mem.read addr := by
    change (initialized q).mem.read addr = _
    rw [f.memory]
    have acc := writes_outside q.mem (q.regs.get .rsp + 32#64) oneWord 4 addr (by rwa [qStack])
    rw [acc, show q.mem = _ from copy.memory]
    have slot := writes_outside p.mem (p.regs.get .rsp) (sourceWord p) 4 addr (by rwa [sp])
    rw [slot, pMem]
  refine ⟨⟨trace, ⟨position, frame, f.live, path.keepsCode c.wrapperCode c.wrapper,
    path.keepsCode c.multiplierCode c.multiplier, ?_, ?_, ?_⟩, ?_, ?_, initialized_one q t f, saved⟩,
    ⟨pLive, nextPC, sp, inputPtr, copy.live, qPC, qStack⟩⟩
  · change (initialized q).regs.get .r13 = _
    rw [f.regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .r13), copy.registers .r13 (by decide)]
    exact ePtr
  · change (initialized q).regs.get .r12 = _
    rw [f.regs, Regs.get_set_same]
    rfl
  · intro j
    refine (Mem.readN_congr _ _ _ 8 (fun k kfit => ?_)).trans (exponent_word_at_entry c j)
    obtain ⟨_, exec⟩ := path
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have within := caller_region_contains_offset _ c.exponentValid (8*j.val+k)
      (by have := j.isLt; change 8*j.val+k < 32; omega)
    apply exec.keeps_unwritable
    intro writable
    rcases c.permissions.write _ writable with l | r
    · exact c.stackExponent _ ⟨l, within⟩
    · exact c.outputExponent _ ⟨r, within⟩
  · change (initialized q).regs.get .rbx = _
    rw [f.regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rbx), copy.registers .rbx (by decide)]
    exact outPtr
  · have qValue : original q = fieldAt p (inputArea c.cpu).base := by
      rw [← inputPtr]
      exact snapshot_value copy
    have qInput : fieldAt p (inputArea c.cpu).base = fieldAt c.cpu (inputArea c.cpu).base := by
      apply field_eq_of_bytes
      intro j
      rw [pMem]
      apply prologue_outside h
      intro hit
      exact c.stackInput _ ⟨hit, caller_region_contains_offset _ c.inputValid j.val j.isLt⟩
    unfold original
    rw [frame, ← qStack]
    refine (field_eq_of_bytes t q _ (fun j => ?_)).trans (qValue.trans qInput)
    change (initialized q).mem.read _ = _
    rw [f.memory]
    apply writes_outside
    have sep := (preserved_original q j).acc
    exact sep

theorem run_entry {base : Val} (c : Call base) : EntryResult c (entered c.cpu) := (run_entry_observed c).1

private theorem seed_events_eq {base : Val} {c d : Call base} {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (ss : s.regs.get .rsp = localStack c.cpu) (ts : t.regs.get .rsp = localStack d.cpu)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (n : Nat) (bound : n ≤ 4) :
    publicEvents (seedCode n) s = publicEvents (seedCode n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split : seedCode (n + 1) = seedCode n ++ [seedInstr n] := by simp [seedCode, List.range_succ]
    have a := seed_effect c s sl ss n (by omega)
    have b := seed_effect d t tl ts n (by omega)
    rw [split, publicEvents_append, publicEvents_append, ih (by omega)]
    simp [publicEvents, seedInstr, storeImmediate, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, a.pc, b.pc, a.regs, b.regs, pc, sp]

theorem entry_events_length (s : Cpu) : (entryEvents s).length = 22 := by
  simp only [entryEvents, List.length_append, publicEvents_length]
  decide +kernel

theorem entry_events_eq {base : Val} {c d : Call base} (same : SameCallerPublic c d) :
    entryEvents c.cpu = entryEvents d.cpu := by
  have localSp : localStack c.cpu = localStack d.cpu := by rw [localStack_sub, localStack_sub, same.stack]
  have a := (run_entry_observed c).2
  have b := (run_entry_observed d).2
  have seedSp := a.seedSp.trans (localSp.trans b.seedSp.symm)
  have seedPc := a.seedPc.trans b.seedPc.symm
  have seed := seed_events_eq a.seedLive b.seedLive a.seedSp b.seedSp seedPc seedSp 4 (by decide)
  have x := seed_effect c _ a.seedLive a.seedSp 4 (by decide)
  have y := seed_effect d _ b.seedLive b.seedSp 4 (by decide)
  have cursorEvents : publicEvents [cursor] (execute (seedCode 4) (snapshot (exchanged (saved c.cpu)) 4)) =
      publicEvents [cursor] (execute (seedCode 4) (snapshot (exchanged (saved d.cpu)) 4)) := by
    change [((execute (seedCode 4) _).rip, cursor, [])] = [((execute (seedCode 4) _).rip, cursor, [])]
    rw [x.pc, y.pc, seedPc]
  have copy := snapshot_events_eq ⟨a.copyLive, b.copyLive, a.copyPc.trans b.copyPc.symm,
    a.copyInput.trans (same.source.trans b.copyInput.symm), a.copySp.trans (localSp.trans b.copySp.symm)⟩
  have cp := prologue c
  have dp := prologue d
  simp only [entryEvents, save_events_eq c.live d.live (c.entry.trans d.entry.symm) same.stack,
    exchange_events_eq cp.live dp.live (cp.pc.trans dp.pc.symm), copy, publicEvents_append, seed, cursorEvents]

end Crypto.Ed25519.FePow.X86_64
