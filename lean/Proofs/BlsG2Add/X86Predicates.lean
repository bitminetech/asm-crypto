import Proofs.BlsG2Add.X86ComparePath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7200000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG2Double (zeroPair)

theorem tested_keeps (s : Cpu) (r d : GPR) (live : s.ms = none) (other : r ≠ d) :
    (execute (maskCode d) s).regs.get r = s.regs.get r := by
  let first := step BlsG2Double.X86_64.compare s
  have tested := step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)
  have firstLive : first.ms = none := by unfold first; rw [BlsG2Double.X86_64.compare,tested]; exact live
  change (execute (maskOps d) first).regs.get r = _
  rw [mask_keeps _ _ _ firstLive other]
  unfold first
  rw [BlsG2Double.X86_64.compare,tested]

private theorem init_keeps (s : Cpu) (l r : Val) (q : GPR) (live : s.ms = none)
    (acc : q ≠ .rax) (left : q ≠ .rcx) (right : q ≠ .rdx) :
    (comparisonInit s l r).regs.get q = s.regs.get q := by
  let p := step (leaQ .rcx (fromReg .rsp l) 8) s
  let t := step (leaQ .rdx (fromReg .rsp r) 8) p
  have first : p = _ := lea_reg s .rcx .rsp l 8 live
  have second : t = _ := lea_reg p .rdx .rsp r 8 (by rw [first]; exact live)
  have last := step_xor_reg_reg (s := t) (len := 2) .d .rax .rax (by rw [second,first]; exact live)
  change (step (zeroReg .rax) t).regs.get q = _
  rw [zeroReg,last,second,first,
    Regs.get_set_ne _ _ _ _ (Ne.symm acc),Regs.get_set_ne _ _ _ _ (Ne.symm right),Regs.get_set_ne _ _ _ _ (Ne.symm left)]

theorem comparison_keeps (s : Cpu) (l r : Val) (dst q : GPR) (live : s.ms = none)
    (different : q ≠ dst) (acc : q ≠ .rax) (left : q ≠ .rcx) (right : q ≠ .rdx) (temp : q ≠ .r8) :
    (execute (compareCode l r dst) s).regs.get q = s.regs.get q := by
  let init := comparisonInit s l r
  have effect := comparison_init s l r live
  have folded := compare_fold init effect.2.2.2.2.2 12
  unfold compareCode
  rw [execute_append,execute_append,compare_repeats]
  exact (tested_keeps _ _ _ folded.live different).trans ((folded.keeps q acc left right temp).trans
    (init_keeps s l r q live acc left right))

theorem scan_keeps (s : Cpu) (src dst r : GPR) (live : s.ms = none)
    (other : r ≠ dst) (acc : r ≠ .rax) (ptr : r ≠ .rcx) :
    (execute (scanCode src dst) s).regs.get r = s.regs.get r := by
  let init := scanStart s src
  have effect := scan_start s src live
  have started : init.ms = none := by unfold init; rw [effect]; exact live
  have stable : init.regs.get r = s.regs.get r := by
    unfold init
    rw [effect,Regs.get_set_ne _ _ _ _ (Ne.symm acc),Regs.get_set_ne _ _ _ _ (Ne.symm ptr)]
  have folded := scanned_fold init started 12
  unfold scanCode
  rw [execute_append,execute_append,scan_repeats]
  exact (tested_keeps _ _ _ folded.live other).trans ((folded.keeps r acc ptr).trans stable)

theorem wrapper_keeps {base : Val} (c : Invocation base) {s t : Cpu} {off next : Nat} {events : List Event}
    (before : AtWrapper c s off) (run : LinkedReplay (family base) c.authority s events t)
    (pc : t.rip = base+BitVec.ofNat 64 next) (live : t.ms = none)
    (mem : t.mem = s.mem) (held : ∀ r ∈ ([.rbx,.rbp,.r12,.rsp] : List GPR), t.regs.get r = s.regs.get r) :
    AtWrapper c t next := by
  refine ⟨⟨pc,⟨(held _ (by decide)).trans before.ready.pointers.first,
    (held _ (by decide)).trans before.ready.pointers.second,(held _ (by decide)).trans before.ready.pointers.destination,
    (held _ (by decide)).trans before.ready.pointers.workspace⟩,
    before.ready.placed.after (by rw [c.pc]; exact run) c.codeRights,live⟩,?_⟩
  refine ⟨?_,?_,?_⟩ <;> rw [mem]
  · exact before.pool.modulus
  · exact before.pool.arithmetic
  · exact before.pool.inverse

def xCompared (s : Cpu) := execute (compareCode 192 288 .r14) s
def yCompared (s : Cpu) := execute (compareCode 384 480 .r15) s

def firstScanned (s : Cpu) := execute (scanCode .rbx .r10) s
def secondScanned (s : Cpu) := execute (scanCode .rbp .r11) s

private theorem address_read {a : Authority} {r : Region} (valid : r.Valid)
    (grant : CanRead r a) (off : Nat) (fit : off+8 ≤ r.bytes) : CanReadQ a (r.base+BitVec.ofNat 64 off) := by
  intro p hit
  obtain ⟨j,bound,rfl⟩ := hit
  change j < 8 at bound
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact grant _ (Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ (by omega))

theorem compare_path {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} {left right : Val} {d : GPR}
    (before : AtWrapper c s off) (checked : checkSelector off (compareCode left right d) = true)
    (a b : Fin 11) (leftOff : left = BitVec.ofNat 64 (96 * a.val)) (rightOff : right = BitVec.ofNat 64 (96 * b.val))
    (registers : ∀ r ∈ ([.rbx,.rbp,.r12,.rsp] : List GPR), r ≠ d) :
    let out := execute (compareCode left right d) s
    LinkedReplay (family base) c.authority s (selectorEvents (compareCode left right d) s) out ∧
      AtWrapper c out (off+236) ∧ out.mem = s.mem ∧
      out.regs.get d = mask (pairEqual (temporaryValue (layout c.cpu) (Crypto.X86_64.byteView s.mem) a)
        (temporaryValue (layout c.cpu) (Crypto.X86_64.byteView s.mem) b)) := by
  let out := execute (compareCode left right d) s
  obtain ⟨value,mem,pc,live⟩ := comparison_value s left right d before.ready.live
  have reads (i : Fin 11) (j : Fin 12) :
      CanReadQ c.authority (s.regs.get .rsp+BitVec.ofNat 64 (96 * i.val)+BitVec.ofNat 64 (8 * j.val)) := by
    rw [before.ready.pointers.workspace]
    apply address_read (r := workSlot (layout c.cpu) i) (workSlot_valid (layout_valid c) i)
    · exact fun p hit => c.readStack p (work_inside c p (workSlot_inside (layout_valid c) i p hit))
    · change _ ≤ 96
      have := j.isLt
      omega
  have data := cmp_grants c.authority s left right d before.ready.live
    (fun i => leftOff.symm ▸ reads a i) (fun i => rightOff.symm ▸ reads b i)
  have mapped : loaded selectedInstructions base s := by
    simpa only [Image.addr,c.pc] using before.ready.placed.images .wrapper
  have rights : CodeAuthority selectedInstructions base c.authority := by
    simpa only [Image.addr,c.pc] using c.codeRights .wrapper
  have run := selector_replay checked before.ready.pc mapped rights data live
  have next : out.rip = base+BitVec.ofNat 64 (off+236) := by
    rw [show out.rip = _ from pc,before.ready.pc,BitVec.ofNat_add,BitVec.add_assoc]
  have kept (r : GPR) (hit : r ∈ ([.rbx,.rbp,.r12,.rsp] : List GPR)) : out.regs.get r = s.regs.get r := by
    have different := registers r hit
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;>
      exact comparison_keeps s left right d _ before.ready.live different (by decide) (by decide) (by decide) (by decide)
  have after := wrapper_keeps c before run next live mem kept
  refine ⟨run,after,mem,?_⟩
  rw [show out.regs.get d = _ from value,leftOff,rightOff,before.ready.pointers.workspace]
  rfl

end Crypto.BlsG2Add.X86_64
