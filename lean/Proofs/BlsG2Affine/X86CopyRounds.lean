import Proofs.BlsG2Affine.X86Copy
import Proofs.BlsG2Affine.X86Public
import Proofs.BlsG2Affine.X86Context
import Proofs.X86_64.Memory64

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority execute_append)
open Crypto.X86_64 (DataByte Event byteView byteView_read64 byteView_write64 savedReg)
open Crypto.X86_64.FieldReplay (Replay fetch_loaded loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.P256.ModAdd.X86_64 (DataGrants fragment_replay)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion copied_outside source_word prefix_subset prefix_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (s.regs.get .rcx + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rcx + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (s.regs.get .rdx + BitVec.ofNat 64 i) = true ∧ a.writable (s.regs.get .rdx + BitVec.ofNat 64 i)) :
    DataGrants a copyBody s := by
  simp only [copyBody, copyLoop, List.take_succ_cons, List.take_zero, DataGrants]
  refine ⟨⟨[⟨false, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, s.regs.get .rdx, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within

private theorem no_data {base : Val} {c : Invocation base} {s : Cpu} {pc : Nat} {op : Instr}
    (atPC : s.rip = c.cpu.rip + BitVec.ofNat 64 pc)
    (bounds : pc + op.len ≤ 199) : PermittedAccesses c.authority s op [] := by
  refine ⟨?_, by simp⟩
  rintro p ⟨j, fit, rfl⟩
  rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply (c.codeRights .wrapper).code
  have size : Crypto.Keccak256.byteLength x86Instructions = 199 := by decide +kernel
  change _ < Crypto.Keccak256.byteLength x86Instructions
  rw [size]
  change j < op.len at fit
  omega

private theorem latch_replay {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 2)
    (ctx : Context c.cpu s) (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i + 14)) (live : s.ms = none) :
    ∃ trace, Replay decoder x86Instructions c.cpu.rip c.authority s [copyDecrement, copyBranch]
      trace (execute [copyDecrement, copyBranch] s) := by
  let q := step copyDecrement s
  have lowered := step_dec_reg (len := 3) .d .r8 (s := s) live
  have dec : q = _ := lowered
  have memory : q.mem = s.mem := (congrArg Cpu.mem dec).trans rfl
  have running : q.ms = none := (congrArg Cpu.ms dec).trans live
  have atBranch : q.rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i + 17) := by
    have first : q.rip = s.rip + 3#64 := (congrArg Cpu.rip dec).trans rfl
    rw [first, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have latchCode : loaded x86Instructions c.cpu.rip q := by
    unfold loaded
    rw [memory]
    exact ctx.mapped .wrapper
  have inCode : copyHead i + 19 ≤ 199 := by
    rw [copy_offset]
    split <;> decide
  have smaller : copyHead i + 14 < 2 ^ 64 := by omega
  have finish : copyHead i + 17 < 2 ^ 64 := by omega
  have first := fetch_loaded (ctx.mapped .wrapper) pc smaller (copy_latch_checked i).1
  have second := fetch_loaded latchCode atBranch finish (copy_latch_checked i).2
  refine ⟨[(s.rip, copyDecrement, []), (q.rip, copyBranch, [])], .step live first (.scalar ⟨.count false .d (.reg .r8), rfl⟩) rfl
    (no_data (c := c) pc (by change copyHead i + 14 + 3 ≤ 199; omega)) ?_⟩
  exact .step running second (.scalar ⟨.branch .ne (-19#64), rfl⟩) rfl
    (no_data (c := c) atBranch (by change copyHead i + 17 + 2 ≤ 199; omega)) (.nil _)

structure CopyPointers (s out : Cpu) (n : Nat) : Prop where
  source : out.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8*n)
  target : out.regs.get .rdx = s.regs.get .rdx + BitVec.ofNat 64 (8*n)
  counter : out.regs.get .r8 = BitVec.ofNat 64 (12-n)
  memory : byteView out.mem = copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) n
  pc : out.rip = s.rip + (if n = 12 then 19#64 else 0#64)
  live : out.ms = none
  kept : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → out.regs.get r = s.regs.get r

def copyRounds (s : Cpu) : Nat → Cpu
  | 0 => s
  | j+1 => execute copyLoop (copyRounds s j)

theorem copy_rounds (s : Cpu) (started : s.regs.get .r8 = 12#64) (live : s.ms = none)
    (target : canonical s.rip = true)
    (d : (copiedRegion (s.regs.get .rdx) 12).Valid) (r : (copiedRegion (s.regs.get .rcx) 12).Valid)
    (separate : (copiedRegion (s.regs.get .rdx) 12).Disjoint (copiedRegion (s.regs.get .rcx) 12))
    (n : Nat) (fit : n ≤ 12) : CopyPointers s (copyRounds s n) n := by
  induction n with
  | zero => exact ⟨by simp [copyRounds], by simp [copyRounds], started, rfl, by simp [copyRounds], live, fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let mid := copyRounds s n
    have next := ih (by omega)
    have n_lt : n < 12 := by omega
    have atPc : mid.rip = s.rip := by simpa only [if_neg (by omega : n ≠ 12), BitVec.add_zero] using next.pc
    let body := execute copyBody mid
    have advance := copy_body_effect mid next.live
    have back : body.rip - 14#64 = s.rip := by rw [advance.pc, BitVec.add_sub_cancel, atPc]
    have last := copy_latch body advance.live (back.symm ▸ target)
    let out := execute [copyDecrement, copyBranch] body
    have countEquals := (advance.kept .r8 (by decide)).trans next.counter
    have count := loop_count ⟨n,n_lt⟩
    change CopyPointers s (execute copyLoop mid) (n+1)
    rw [loop_split, execute_append]
    refine ⟨?_, ?_, ?_, ?_, ?_, last.2.2.2.1, ?_⟩
    · rw [last.2.2.2.2 .rcx (by decide), advance.src, next.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [last.2.2.2.2 .rdx (by decide), advance.dst, next.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [last.2.1, copyNextCount, countEquals]
      exact count.1
    · rw [last.2.2.1, advance.memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (mid.regs.get .rdx) ((byteView mid.mem).read64 (mid.regs.get .rcx)) = _
      rw [next.target, next.source, next.memory, source_word _ _ _ _ _ _ d r (.inr separate) (Nat.le_refl _) n_lt]
      rfl
    · rw [last.1, copyNextCount, countEquals, count.2]
      change (if decide (n + 1 = 12) = true then body.rip + 5#64 else body.rip - 14#64) = _
      by_cases endLoop : n + 1 = 12
      · have bodyPc : body.rip = s.rip + 14#64 := advance.pc.trans (congrArg (· + 14#64) atPc)
        simp only [endLoop, decide_true, if_true, bodyPc, BitVec.add_assoc]
        rfl
      · simp only [endLoop, decide_false, Bool.false_eq_true, if_false, back, BitVec.add_zero]
    · intro r hA hC hD hN
      have apart : r ∉ [GPR.rax, .rcx, .rdx] := by simp [hA,hC,hD]
      exact (last.2.2.2.2 r hN).trans ((advance.kept r apart).trans (next.kept r hA hC hD hN))

open Crypto.AES128CTR.X86_64 (observations observations_append)

private theorem copy_loop_forms : copyLoop.all wrapperShape = true := by decide +kernel

private theorem loop_trace {s t : Cpu} (pc : s.rip = t.rip) (source : s.regs.get .rcx = t.regs.get .rcx)
    (target : s.regs.get .rdx = t.regs.get .rdx) (sl : s.ms = none) (tl : t.ms = none) :
    observations copyLoop s = observations copyLoop t := by
  simp only [copyLoop, observations]
  rw [step_mov_reg_mem .q .rax _ sl rfl, step_mov_reg_mem .q .rax _ tl rfl,
    step_mov_mem_reg .q _ .rax (by exact sl) rfl, step_mov_mem_reg .q _ .rax (by exact tl) rfl,
    add_imm _ .rcx (by exact sl), add_imm _ .rcx (by exact tl),
    add_imm _ .rdx (by exact sl), add_imm _ .rdx (by exact tl),
    step_dec_reg .d .r8 (by exact sl), step_dec_reg .d .r8 (by exact tl)]
  simp (config := {decide := true}) [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.get_set_ne, pc, source, target]

private theorem replay_append {base : Val} {a : Authority} {s t u : Cpu} {front back : List Instr}
    {es fs : List Event} (first : Replay decoder x86Instructions base a s front es t)
    (second : Replay decoder x86Instructions base a t back fs u) :
    Replay decoder x86Instructions base a s (front ++ back) (es ++ fs) u := by
  induction first with
  | nil => exact second
  | step live fetch shape observed grants rest ih =>
    exact .step live fetch shape observed grants (ih second)

private theorem body_eq {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 2)
    (ctx : Context c.cpu s) (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i)) (live : s.ms = none)
    (read : ∀ j < 8, canonical (s.regs.get .rcx + BitVec.ofNat 64 j) = true ∧ c.authority.readable (s.regs.get .rcx + BitVec.ofNat 64 j))
    (write : ∀ j < 8, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧ c.authority.writable (s.regs.get .rdx + BitVec.ofNat 64 j))
    (next : Context c.cpu (execute copyBody s)) :
    ∃ events, Replay decoder x86Instructions c.cpu.rip c.authority s copyLoop events (execute copyLoop s) := by
  have middle := copy_body_effect s live
  obtain ⟨a, first⟩ := fragment_replay (copy_body_checked i) pc (ctx.mapped .wrapper) (c.codeRights .wrapper)
    (word_grants s c.authority live read write) middle.live
  have secondPC : (execute copyBody s).rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i + 14) := by
    rw [middle.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨b, last⟩ := latch_replay c i next secondPC middle.live
  rw [loop_split, execute_append]
  exact ⟨a ++ b, replay_append (wrapper_replay first (by decide +kernel)) last⟩

def roundEvents (s : Cpu) : Nat → List Event
  | 0 => []
  | j + 1 => roundEvents s j ++ observations copyLoop (copyRounds s j)

private theorem word_agrees {current : Cpu} {base : Val} (c : Invocation base)
    (i : Fin 2) (j : Nat) (fit : j < 12)
    (source : current.regs.get .rcx = (Operand.temporary 0).address (layout c.cpu) + BitVec.ofNat 64 (8*j))
    (target : current.regs.get .rdx = (Operand.output i).address (layout c.cpu) + BitVec.ofNat 64 (8*j))
    (before : Context c.cpu current) (live : current.ms = none) :
    Context c.cpu (execute copyBody current) := by
  apply before.advance (c := c)
  intro p outside
  rw [(copy_body_effect current live).memory, byteView_write64, byteView_read64]
  have one : copyWords (byteView current.mem) (current.regs.get .rdx) (current.regs.get .rcx) 1 =
    (byteView current.mem).write64 (current.regs.get .rdx) ((byteView current.mem).read64 (current.regs.get .rcx)) := by
    simp only [copyWords, Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero]
  rw [← one]
  have dv := (Operand.output i).valid (valid_layout c)
  have plus : ((Operand.output i).address (layout c.cpu) + BitVec.ofNat 64 (8*j)).toNat =
      ((Operand.output i).address (layout c.cpu)).toNat + 8*j := by
    have bound := dv
    change ((Operand.output i).address (layout c.cpu)).toNat + 96 ≤ 2 ^ 64 at bound
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8*j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have wordFits : (copiedRegion (current.regs.get .rdx) 1).Valid := by
    unfold copiedRegion
    have bound := dv
    change ((Operand.output i).address (layout c.cpu)).toNat + 96 ≤ 2 ^ 64 at bound
    change (current.regs.get .rdx).toNat + 8 ≤ 2 ^ 64
    rw [target, plus]
    omega
  apply copied_outside _ _ _ _ wordFits
  intro overlap
  apply outside
  apply output_exclusive c (.output i) (by intro eq; cases eq)
  change (current.regs.get .rdx).toNat ≤ p.toNat ∧ p.toNat < (current.regs.get .rdx).toNat + 8 at overlap
  change ((Operand.output i).address (layout c.cpu)).toNat ≤ p.toNat ∧ p.toNat < ((Operand.output i).address (layout c.cpu)).toNat + 96
  rw [target, plus] at overlap
  omega

theorem copy_head_bound (i : Fin 2) :
    copyHead i < Crypto.Keccak256.byteLength x86Instructions := by
  fin_cases i <;> decide +kernel

theorem copy_span (i : Fin 2) :
    ((copySetup i).map Instr.len).sum + 19 = afterBytes ⟨.output i, .square (.temporary 0)⟩ := by
  fin_cases i <;> decide +kernel

theorem setup_forms (i : Fin 2) : (copySetup i).all wrapperShape = true := by
  fin_cases i <;> decide +kernel

theorem replay_rounds {base : Val} (c : Invocation base) (i : Fin 2) (s : Cpu)
    (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i))
    (src : s.regs.get .rcx = (Operand.temporary 0).address (layout c.cpu))
    (dst : s.regs.get .rdx = (Operand.output i).address (layout c.cpu))
    (counter : s.regs.get .r8 = 12#64) (live : s.ms = none)
    (ctx : Context c.cpu s) (n : Nat) (fit : n ≤ 12) :
    Path c.cpu c.authority s (roundEvents s n) (copyRounds s n) ∧ Context c.cpu (copyRounds s n) := by
  have rd := (Operand.temporary 0).valid (valid_layout c)
  have wr := (Operand.output i).valid (valid_layout c)
  have disjoint := Operand.disjoint (valid_layout c) (show Operand.output i ≠ Operand.temporary 0 by intro eq; cases eq)
  have addressCanonical : canonical s.rip = true := by
    rw [pc]
    exact ((c.codeRights .wrapper).code (copyHead i) (copy_head_bound i)).1
  have effect (k : Nat) (allowed : k ≤ 12) := copy_rounds s counter live addressCanonical
    (by rw [dst]; exact wr) (by rw [src]; exact rd) (by rw [dst, src]; exact disjoint) k allowed
  induction n with
  | zero => exact ⟨.nil _, ctx⟩
  | succ j ih =>
    have valid : j < 12 := by omega
    obtain ⟨walk, context⟩ := ih (by omega)
    let current := copyRounds s j
    have progress := effect j (by omega)
    have atPC : current.rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i) := by
      rw [progress.pc, if_neg (by omega : j ≠ 12), BitVec.add_zero, pc]
    have reader := read_operand c (.temporary 0) (by decide)
    have writer := write_operand c (.output i) (by intro eq; cases eq)
    have grabRead (k : Nat) (small : k < 8) := reader _ (caller_region_contains_offset _
      rd (8*j+k) (by change 8*j+k < 96; omega))
    have grabWrite (k : Nat) (small : k < 8) := writer _ (caller_region_contains_offset _
      wr (8*j+k) (by change 8*j+k < 96; omega))
    have after := word_agrees c i j valid (progress.source.trans (congrArg (· + BitVec.ofNat 64 (8*j)) src))
      (progress.target.trans (congrArg (· + BitVec.ofNat 64 (8*j)) dst)) context progress.live
    obtain ⟨events, round⟩ := body_eq c i context atPC progress.live
      (fun k h => by rw [progress.source, src, BitVec.add_assoc, ← BitVec.ofNat_add]; exact grabRead k h)
      (fun k h => by rw [progress.target, dst, BitVec.add_assoc, ← BitVec.ofNat_add]; exact grabWrite k h) after
    have next : Context c.cpu (execute copyLoop current) := by
      rw [loop_split, execute_append]
      have bodyEffect := copy_body_effect current progress.live
      have target : canonical ((execute copyBody current).rip - 14#64) = true := by
        rw [bodyEffect.pc, BitVec.add_sub_cancel, atPC, ← pc]
        exact addressCanonical
      have mem := (copy_latch _ bodyEffect.live target).2.2.1
      exact after.advance (c := c) (fun _ _ => by rw [mem])
    have eventEq := observed round copy_loop_forms
    refine ⟨?_, next⟩
    rw [roundEvents, ← eventEq]
    exact walk.append (by simpa only [List.append_nil] using Path.localSegment round (.nil _))

theorem rounds_public {s t : Cpu} (pc : s.rip = t.rip) (source : s.regs.get .rcx = t.regs.get .rcx)
    (target : s.regs.get .rdx = t.regs.get .rdx) (sl : s.ms = none) (tl : t.ms = none)
    (cs : s.regs.get .r8 = 12#64) (ct : t.regs.get .r8 = 12#64) (safe : canonical s.rip = true)
    (dv : (copiedRegion (s.regs.get .rdx) 12).Valid) (sv : (copiedRegion (s.regs.get .rcx) 12).Valid)
    (apart : (copiedRegion (s.regs.get .rdx) 12).Disjoint (copiedRegion (s.regs.get .rcx) 12))
    (n : Nat) (fit : n ≤ 12) : roundEvents s n = roundEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have left := copy_rounds s cs sl safe dv sv apart n (by omega)
    have right := copy_rounds t ct tl (pc ▸ safe) (target ▸ dv) (source ▸ sv) (target ▸ source ▸ apart) n (by omega)
    rw [roundEvents, roundEvents, ih (by omega)]
    exact congrArg (roundEvents t n ++ ·) (loop_trace (by rw [left.pc,right.pc,pc])
      (by rw [left.source,right.source,source]) (by rw [left.target,right.target,target]) left.live right.live)

theorem rounds_length (s : Cpu) (n : Nat) : (roundEvents s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have obs_len (ops : List Instr) (cpu : Cpu) : (observations ops cpu).length = ops.length := by
      induction ops generalizing cpu with
      | nil => rfl
      | cons _ _ ih => simp [observations,ih]
    rw [roundEvents, List.length_append, ih, obs_len]
    rfl

end Crypto.BlsG2Affine.X86_64
