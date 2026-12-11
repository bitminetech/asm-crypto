import Proofs.Ed25519PublicKey.X86SharedCallerTrace
import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.X86_64.Memory64

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private def operand (r : GPR) (off : Nat) := Operand.mem {base := some r, disp := BitVec.ofNat 64 off}

def snapshotWord (src : GPR) (srcOffset dstOffset : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (operand src srcOffset), if srcOffset = 0 then 3 else 4⟩,
    ⟨.mov .q (operand .rsp dstOffset) (.reg .rax), if dstOffset = 0 then 4 else if dstOffset < 128 then 5 else 8⟩]

private def readWordInstr (r : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := BitVec.ofNat 64 off}), if off = 0 then 3 else 4⟩
private def storeWordInstr (off : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.reg .rax),
    if off = 0 then 4 else if off < 128 then 5 else 8⟩

private theorem snapshotWord_split (src : GPR) (so dst : Nat) :
    snapshotWord src so dst = [readWordInstr src so, storeWordInstr dst] := rfl

structure SnapshotWordControl (r : GPR) (s out : Cpu) (length : Val) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  source : out.regs.get r = s.regs.get r
  destination : out.regs.get .rbx = s.regs.get .rbx
  pc : out.rip = s.rip + length
  running : out.ms = none

private theorem snapshotRead_effect (s : Cpu) (r : GPR) (off : Nat) (live : s.ms = none) :
    step (readWordInstr r off) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get r + BitVec.ofNat 64 off))
      rip := s.rip + BitVec.ofNat 64 (readWordInstr r off).len} := by
  unfold readWordInstr
  change step ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := BitVec.ofNat 64 off}), _⟩ s = _
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [Value.writeView_q, Ea.addr, Ea.offset]

private theorem snapshotStore_effect (s : Cpu) (off : Nat) (live : s.ms = none) :
    step (storeWordInstr off) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 off) (s.regs.get .rax)
      rip := s.rip + BitVec.ofNat 64 (storeWordInstr off).len} := by
  unfold storeWordInstr
  change step ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.reg .rax), _⟩ s = _
  rw [step_mov_mem_reg .q _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.getReg]

private theorem snapshotRead_observed (s : Cpu) (r : GPR) (off : Nat) :
    localAccesses s (readWordInstr r off) = some [⟨false, s.regs.get r + BitVec.ofNat 64 off, 8⟩] := by
  simp [readWordInstr, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

private theorem snapshotStore_observed (s : Cpu) (off : Nat) :
    localAccesses s (storeWordInstr off) = some [⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩] := by
  simp [storeWordInstr, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

private theorem snapshotWord_control (s : Cpu) (r : GPR) (so dst : Nat) (live : s.ms = none)
    (safe : r ≠ .rax) :
    SnapshotWordControl r s (run (snapshotWord r so dst) s)
      (BitVec.ofNat 64 (readWordInstr r so).len + BitVec.ofNat 64 (storeWordInstr dst).len) := by
  let mid := step (readWordInstr r so) s
  have read := snapshotRead_effect s r so live
  have alive : mid.ms = none := (congrArg Cpu.ms read).trans live
  have store := snapshotStore_effect mid dst alive
  rw [snapshotWord_split]
  change SnapshotWordControl r s (step (storeWordInstr dst) mid) _
  rw [store, show mid = _ from read]
  exact ⟨Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), Regs.get_set_ne _ _ _ _ safe.symm,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx), BitVec.add_assoc _ _ _, live⟩

private theorem snapshotWord_observed (s : Cpu) (r : GPR) (so dst : Nat) (live : s.ms = none) :
    observeScalarCode (snapshotWord r so dst) s =
      [(s.rip, readWordInstr r so, [⟨false, s.regs.get r + BitVec.ofNat 64 so, 8⟩]),
        (s.rip + BitVec.ofNat 64 (readWordInstr r so).len, storeWordInstr dst,
          [⟨true, s.regs.get .rsp + BitVec.ofNat 64 dst, 8⟩])] := by
  rw [snapshotWord_split]
  let mid := step (readWordInstr r so) s
  have read := snapshotRead_effect s r so live
  have stack : mid.regs.get .rsp = s.regs.get .rsp := by
    rw [show mid = _ from read]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)
  have pc : mid.rip = s.rip + BitVec.ofNat 64 (readWordInstr r so).len := congrArg Cpu.rip read
  change [(s.rip, _, (localAccesses s (readWordInstr r so)).getD []),
    (mid.rip, _, (localAccesses mid (storeWordInstr dst)).getD [])] = _
  rw [snapshotRead_observed, snapshotStore_observed, pc, stack]
  rfl

private theorem observeScalarCode_append (a b : List Instr) (s : Cpu) :
    observeScalarCode (a ++ b) s = observeScalarCode a s ++ observeScalarCode b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observeScalarCode, ih, run, List.foldl_cons]

private theorem runAppend (a b : List Instr) (s : Cpu) :
    run (a ++ b) s = run b (run a s) := by simp only [run, List.foldl_append]

def snapshotWords (r : GPR) (dst n : Nat) :=
  (List.range n).flatMap (fun i => snapshotWord r (8 * i) (dst + 8 * i))

set_option maxRecDepth 8192 in
theorem snapshotWords_tracePublic {s t : Cpu} (r : GPR) (dst : Nat) (safe : r ≠ .rax)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : s.regs.get r = t.regs.get r)
    (liveS : s.ms = none) (liveT : t.ms = none) (n : Nat) :
    let code := snapshotWords r dst n
    observeScalarCode code s = observeScalarCode code t ∧
      (run code s).rip = (run code t).rip ∧ (run code s).regs.get .rsp = s.regs.get .rsp ∧
      (run code t).regs.get .rsp = t.regs.get .rsp ∧ (run code s).regs.get r = s.regs.get r ∧
      (run code t).regs.get r = t.regs.get r ∧ (run code s).regs.get .rbx = s.regs.get .rbx ∧
      (run code t).regs.get .rbx = t.regs.get .rbx ∧ (run code s).ms = none ∧ (run code t).ms = none := by
  induction n with
  | zero => exact ⟨rfl, pc, rfl, rfl, rfl, rfl, rfl, rfl, liveS, liveT⟩
  | succ n ih =>
    obtain ⟨prev, afterPC, spS, spT, srcS, srcT, destS, destT, aliveS, aliveT⟩ := ih
    let midS := run (snapshotWords r dst n) s
    let midT := run (snapshotWords r dst n) t
    have a := snapshotWord_control midS r (8 * n) (dst + 8 * n) aliveS safe
    have b := snapshotWord_control midT r (8 * n) (dst + 8 * n) aliveT safe
    have same : observeScalarCode (snapshotWord r (8 * n) (dst + 8 * n)) midS =
        observeScalarCode (snapshotWord r (8 * n) (dst + 8 * n)) midT := by
      rw [snapshotWord_observed _ _ _ _ aliveS, snapshotWord_observed _ _ _ _ aliveT, afterPC,
        srcS.trans (src.trans srcT.symm), spS.trans (sp.trans spT.symm)]
    have code : snapshotWords r dst (n + 1) = snapshotWords r dst n ++ snapshotWord r (8 * n) (dst + 8 * n) := by
      simp [snapshotWords, List.range_succ, List.flatMap_append]
    dsimp only
    rw [code, runAppend, runAppend]
    refine ⟨?_, ?_, a.stack.trans spS, b.stack.trans spT, a.source.trans srcS, b.source.trans srcT,
      a.destination.trans destS, b.destination.trans destT, a.running, b.running⟩
    · rw [observeScalarCode_append, observeScalarCode_append]
      exact congrArg₂ List.append prev same
    · change (run (snapshotWord r (8 * n) (dst + 8 * n)) midS).rip =
        (run (snapshotWord r (8 * n) (dst + 8 * n)) midT).rip
      rw [a.pc, b.pc, afterPC]

private theorem snapshotWord_keepsRegister (s : Cpu) (r : GPR) (so dst : Nat) (live : s.ms = none)
    (q : GPR) (safe : q ≠ .rax) :
    (run (snapshotWord r so dst) s).regs.get q = s.regs.get q := by
  let mid := step (readWordInstr r so) s
  have load := snapshotRead_effect s r so live
  have after : mid.ms = none := (congrArg Cpu.ms load).trans live
  have store := snapshotStore_effect mid dst after
  rw [snapshotWord_split]
  change (step (storeWordInstr dst) mid).regs.get q = _
  rw [store, show mid = _ from load]
  exact Regs.get_set_ne _ _ _ _ safe.symm

theorem snapshotWords_keepsRegister (s : Cpu) (r : GPR) (dst : Nat) (live : s.ms = none)
    (q : GPR) (safe : q ≠ .rax) (n : Nat) :
    (run (snapshotWords r dst n) s).regs.get q = s.regs.get q ∧ (run (snapshotWords r dst n) s).ms = none := by
  induction n with
  | zero => exact ⟨rfl, live⟩
  | succ n ih =>
    have code : snapshotWords r dst (n + 1) = snapshotWords r dst n ++ snapshotWord r (8 * n) (dst + 8 * n) := by
      simp [snapshotWords, List.range_succ, List.flatMap_append]
    rw [code, runAppend]
    have kept := snapshotWord_keepsRegister (run (snapshotWords r dst n) s) r (8 * n) (dst + 8 * n) ih.2 q safe
    have alive : (run (snapshotWord r (8 * n) (dst + 8 * n)) (run (snapshotWords r dst n) s)).ms = none := by
      let mid := step (readWordInstr r (8 * n)) (run (snapshotWords r dst n) s)
      have a := snapshotRead_effect (run (snapshotWords r dst n) s) r (8 * n) ih.2
      have midLive : mid.ms = none := (congrArg Cpu.ms a).trans ih.2
      have b := snapshotStore_effect mid (dst + 8 * n) midLive
      rw [snapshotWord_split]
      exact (congrArg Cpu.ms b).trans midLive
    exact ⟨kept.trans ih.1, alive⟩


open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

private theorem snapshotWord_frame (s : Cpu) (r : GPR) (so dst : Nat) (live : s.ms = none)
    (p : Val) (away : 8 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 dst)).toNat) :
    (byteView (run (snapshotWord r so dst) s).mem).cells p = (byteView s.mem).cells p := by
  let mid := step (readWordInstr r so) s
  have load := snapshotRead_effect s r so live
  have after : mid.ms = none := (congrArg Cpu.ms load).trans live
  have store := snapshotStore_effect mid dst after
  rw [snapshotWord_split]
  change (byteView (step (storeWordInstr dst) mid).mem).cells p = _
  rw [store, show mid = _ from load, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), byteView_write64]
  simpa [writeWords] using writeWords_outside (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 dst)
    (fun _ => s.mem.readSize .q (s.regs.get r + BitVec.ofNat 64 so)) 1 p away

set_option maxRecDepth 8192 in
theorem snapshotWords_frame (s : Cpu) (r : GPR) (dst n : Nat) (live : s.ms = none)
    (p : Val) (away : ∀ j < n, 8 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 (dst + 8 * j))).toNat) :
    (byteView (run (snapshotWords r dst n) s).mem).cells p = (byteView s.mem).cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have code : snapshotWords r dst (n + 1) = snapshotWords r dst n ++ snapshotWord r (8 * n) (dst + 8 * n) := by
      simp [snapshotWords, List.range_succ, List.flatMap_append]
    let mid := run (snapshotWords r dst n) s
    have regs := snapshotWords_keepsRegister s r dst live .rsp (by decide) n
    have stop : 8 ≤ (p - (mid.regs.get .rsp + BitVec.ofNat 64 (dst + 8 * n))).toNat := by
      rw [show mid.regs.get .rsp = _ from regs.1]
      exact away n (by omega)
    rw [code, runAppend]
    exact (snapshotWord_frame mid r (8 * n) (dst + 8 * n) regs.2 p stop).trans
      (ih (fun j fit => away j (by omega)))


open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

def snapshotSourceWord (s : Cpu) (r : GPR) (i : Nat) : Val :=
  s.mem.readSize .q (s.regs.get r + BitVec.ofNat 64 (8 * i))

private theorem snapshotWord_memory (s : Cpu) (r : GPR) (i dst : Nat) (live : s.ms = none) :
    (run (snapshotWord r (8 * i) dst) s).mem =
      s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 dst) (snapshotSourceWord s r i) := by
  let mid := step (readWordInstr r (8 * i)) s
  have load := snapshotRead_effect s r (8 * i) live
  have after : mid.ms = none := (congrArg Cpu.ms load).trans live
  have store := snapshotStore_effect mid dst after
  rw [snapshotWord_split]
  change (step (storeWordInstr dst) mid).mem = _
  rw [store, show mid = _ from load, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_same]
  rfl

def SnapshotSourceDisjoint (s : Cpu) (r : GPR) (dst n : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin 8,
    8 * i.val ≤ (s.regs.get r + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (s.regs.get .rsp + BitVec.ofNat 64 dst)).toNat

set_option maxRecDepth 8192 in
theorem snapshotWords_effect (s : Cpu) (r : GPR) (dst total : Nat) (live : s.ms = none)
    (safe : r ≠ .rax) (apart : SnapshotSourceDisjoint s r dst total) (n : Nat) (fit : n ≤ total) :
    byteView (run (snapshotWords r dst n) s).mem =
      writeWords (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 dst) (snapshotSourceWord s r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := run (snapshotWords r dst n) s
    have a := snapshotWords_keepsRegister s r dst live r safe n
    have b := snapshotWords_keepsRegister s r dst live .rsp (by decide) n
    have prior := ih (by omega)
    have nextWord : snapshotSourceWord mid r n = snapshotSourceWord s r n := by
      unfold snapshotSourceWord
      rw [show mid.regs.get r = _ from a.1, byteView_read64, byteView_read64, show byteView mid.mem = _ from prior]
      exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ n _ (apart ⟨n, by omega⟩ j))
    have code : snapshotWords r dst (n + 1) = snapshotWords r dst n ++ snapshotWord r (8 * n) (dst + 8 * n) := by
      simp [snapshotWords, List.range_succ, List.flatMap_append]
    rw [code, runAppend]
    have store := snapshotWord_memory mid r n (dst + 8 * n) a.2
    rw [store, byteView_write64, nextWord, show mid.regs.get .rsp = _ from b.1,
      show byteView mid.mem = _ from prior, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

theorem snapshotWords_word (s : Cpu) (r : GPR) (dst n : Nat) (live : s.ms = none) (safe : r ≠ .rax)
    (apart : SnapshotSourceDisjoint s r dst n) (limit : 8 * n < 2^64) (i : Fin n) :
    (run (snapshotWords r dst n) s).mem.readSize .q
      (s.regs.get .rsp + BitVec.ofNat 64 dst + BitVec.ofNat 64 (8 * i.val)) =
      snapshotSourceWord s r i.val := by
  rw [byteView_read64, snapshotWords_effect s r dst n live safe apart n (by rfl)]
  exact writeWords_word _ _ _ n i.val i.isLt limit


open Crypto.Baseline
open Crypto.X86_64 (DataByte)

private theorem snapshotWord_permission (s : Cpu) (auth : Authority) (r : GPR) (so dst : Nat)
    (live : s.ms = none)
    (read : ∀ p, DataByte ⟨false, s.regs.get r + BitVec.ofNat 64 so, 8⟩ p → canonical p = true ∧ auth.readable p)
    (write : ∀ p, DataByte ⟨true, s.regs.get .rsp + BitVec.ofNat 64 dst, 8⟩ p → canonical p = true ∧ auth.writable p) :
    observedDataGrants auth (snapshotWord r so dst) s := by
  let mid := step (readWordInstr r so) s
  have reg : mid.regs.get .rsp = s.regs.get .rsp := by
    rw [show mid = _ from snapshotRead_effect s r so live]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)
  rw [snapshotWord_split]
  refine ⟨⟨_, snapshotRead_observed s r so, ?_⟩, ⟨_, snapshotStore_observed mid dst, ?_⟩, trivial⟩
  · intro e h p fit
    rw [List.mem_singleton] at h
    subst e
    exact read p fit
  · intro e h p fit
    rw [List.mem_singleton] at h
    subst e
    rw [reg] at fit
    exact write p fit

noncomputable def snapshotLength (dst : Nat) : Nat → Val
  | 0 => 0#64
  | n + 1 => snapshotLength dst n +
      (BitVec.ofNat 64 (readWordInstr .rdx (8 * n)).len +
       BitVec.ofNat 64 (storeWordInstr (dst + 8 * n)).len)

set_option maxRecDepth 8192 in
theorem snapshotWords_admitted (s : Cpu) (auth : Authority) (r : GPR) (dst n : Nat)
    (safe : r ≠ .rax) (live : s.ms = none)
    (read : ∀ i < n, ∀ p, DataByte ⟨false, s.regs.get r + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ auth.readable p)
    (write : ∀ i < n, ∀ p, DataByte ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (dst + 8 * i), 8⟩ p →
      canonical p = true ∧ auth.writable p) :
    observedDataGrants auth (snapshotWords r dst n) s ∧
    SnapshotWordControl r s (run (snapshotWords r dst n) s) (snapshotLength dst n) := by
  induction n with
  | zero => exact ⟨trivial, ⟨rfl, rfl, rfl, (BitVec.add_zero _).symm, live⟩⟩
  | succ n ih =>
    obtain ⟨prior, before⟩ := ih (fun i h => read i (by omega)) (fun i h => write i (by omega))
    let mid := run (snapshotWords r dst n) s
    have layout : snapshotWords r dst (n + 1) = snapshotWords r dst n ++ snapshotWord r (8 * n) (dst + 8 * n) := by
      simp [snapshotWords, List.range_succ, List.flatMap_append]
    rw [layout, runAppend]
    have a := snapshotWord_control mid r (8 * n) (dst + 8 * n) before.running safe
    refine ⟨(observedGrants_append _ _ _ _).mpr ⟨prior,
      snapshotWord_permission mid auth r _ _ before.running (fun p h => ?_) (fun p h => ?_)⟩,
      ⟨a.stack.trans before.stack, a.source.trans before.source, a.destination.trans before.destination, ?_, a.running⟩⟩
    · rw [show mid.regs.get r = _ from before.source] at h
      exact read n (by omega) p h
    · rw [show mid.regs.get .rsp = _ from before.stack] at h
      exact write n (by omega) p h
    · rw [a.pc, before.pc, BitVec.add_assoc]
      rfl

theorem pointSnapshotByteLength : snapshotLength 256 16 = 191#64 := by decide +kernel

end Crypto.Ed25519.PublicKey.X86_64
