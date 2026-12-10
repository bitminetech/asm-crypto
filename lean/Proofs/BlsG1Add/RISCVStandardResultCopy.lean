import Proofs.BlsG1Add.RISCVStandardOutput
import Proofs.BlsG1Add.RISCVStandardReturn
import Proofs.BlsFp12Conjugate.RISCVPath
import Proofs.BlsG1Add.RISCVPublic

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero reg_put reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar PublicFlow)
open Public (public_fragment publicPath)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded run_core DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy target copy_iteration copyLoop copyData copyControl copy_parts)
open Crypto.BlsG1Double (pointRegion pointValue chosen_point)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.AES128CTR.RISCV64 (linear_run_pc)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

structure CopyEffect (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (BlsFp12Conjugate.RISCV64.source s) n
  pc : out.pc = (if n = 18 then s.pc + 18#64 else s.pc)
  src : BlsFp12Conjugate.RISCV64.source out = BlsFp12Conjugate.RISCV64.source s + BitVec.ofNat 64 (8 * n)
  dst : target out = target s + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = 18#64 - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5
  dstSaved : out.reg 9#5 = s.reg 9#5
  srcSaved : out.reg 18#5 = s.reg 18#5

private theorem last_word (n : Nat) (fit : n < 18) :
    (18#64 - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = 18 := by
  constructor
  · intro h
    have word : 18#64 = BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.ofNat_add]
      have restore := BitVec.sub_add_cancel (18#64) (BitVec.ofNat 64 n)
      rw [h, BitVec.add_comm] at restore
      exact restore.symm
    have values := congrArg BitVec.toNat word
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at values
    omega
  · intro h
    have : n = 17 := by omega
    subst n
    decide

set_option maxRecDepth 10000 in
private theorem copy_prefix_effect (s : CPU) (initial : s.reg 7#5 = 18#64)
    (d : (copiedRegion (target s) 18).Valid) (r : (copiedRegion (BlsFp12Conjugate.RISCV64.source s) 18).Valid)
    (shares : target s = BlsFp12Conjugate.RISCV64.source s ∨ (copiedRegion (target s) 18).Disjoint (copiedRegion (BlsFp12Conjugate.RISCV64.source s) 18))
    (n : Nat) (fits : n ≤ 18) : CopyEffect s (runCopy s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [runCopy], by simp [runCopy], by simpa using initial, rfl, rfl, rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := runCopy s n
    obtain ⟨mem, src, dst, counter, pc, stack, savedDst, savedSrc⟩ := copy_iteration mid
    have stepCount : n < 18 := by omega
    change CopyEffect s (runDecoded copyLoop mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans earlier.stack,
      savedDst.trans earlier.dstSaved, savedSrc.trans earlier.srcSaved⟩
    · rw [mem, earlier.dst, earlier.src, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) stepCount]
      rfl
    · rw [pc, earlier.pc, if_neg (by omega : n ≠ 18), earlier.count]
      by_cases last : n + 1 = 18
      · simp only [if_pos last, if_pos ((last_word _ stepCount).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_word _ stepCount).mp last)]
    · rw [src, earlier.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, earlier.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [counter, earlier.count, BitVec.sub_sub, BitVec.ofNat_add]

def resultCopyStart (s : CPU) := execute resultCopySetup s

def resultCopied (s : CPU) := runCopy (resultCopyStart s) 18

def resultCopyTrace (s : CPU) := observations (aesOps resultCopySetup) s ++
  BlsFp12Conjugate.RISCV64.loopObservations (resultCopyStart s) 18

structure ResultCopyHeader (s t : CPU) : Prop where
  pc : t.pc = s.pc+8#64
  src : t.reg 29#5 = s.reg 2#5+576#64
  dst : t.reg 30#5 = s.reg 19#5
  count : t.reg 7#5 = 18#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

theorem result_copy_header (s : CPU) : ResultCopyHeader s (resultCopyStart s) := by
  constructor <;>
    simp [resultCopyStart,resultCopySetup,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc,show s.reg 0#5 = 0#64 from reg_zero s]

structure ResultCopyReady {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = c.cpu.pc+390#64
  stack : s.reg 2#5 = (layout c.cpu).work
  output : s.reg 19#5 = (layout c.cpu).destination
  placed : Placed c.cpu s
  grants : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true

structure ResultCopyDone {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = c.cpu.pc+416#64
  stack : t.reg 2#5 = (layout c.cpu).work
  value : pointValue t.mem (layout c.cpu).destination = pointValue s.mem ((layout c.cpu).work+576#64)
  frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → t.mem.cells p = s.mem.cells p

private theorem result_copy_sites :
    checkFragment StandardImage.riscvInstructions 390 (aesOps resultCopySetup) = true ∧
    checkFragment StandardImage.riscvInstructions 398 copyData = true ∧
    checkFragment StandardImage.riscvInstructions 406 copyControl = true := by decide +kernel

theorem copy_result_path {base : Addr} (c : Invocation base) {s : CPU} (ready : ResultCopyReady c s) :
    Path c.cpu s (resultCopyTrace s) (resultCopied s) ∧ ResultCopyDone c s (resultCopied s) := by
  let head := resultCopyStart s
  have header := result_copy_header s
  have setup := fragment_path ready.placed ready.pc result_copy_sites.1 (DataGrants.no_memory _ _ (by decide +kernel))
  have pc : head.pc = c.cpu.pc+398#64 := by rw [header.pc,ready.pc,BitVec.add_assoc]; rfl
  have srcPtr : BlsFp12Conjugate.RISCV64.source head = (layout c.cpu).work+576#64 := header.src.trans (congrArg (·+576#64) ready.stack)
  have dstPtr : target head = (layout c.cpu).destination := header.dst.trans ready.output
  have effect (n : Nat) (fits : n ≤ 18) : CopyEffect head (runCopy head n) n :=
    copy_prefix_effect head header.count (by rw [dstPtr]; exact c.outputValid)
      (by rw [srcPtr]; exact work_extent c 576 (by decide))
      (by rw [srcPtr,dstPtr]; exact .inr (fun p hit => c.stackOutput p ⟨work_contains c 576 (by decide) p hit.2,hit.1⟩))
      n fits
  have loop (n : Nat) (fits : n ≤ 18) :
      Path c.cpu head (BlsFp12Conjugate.RISCV64.loopObservations head n) (runCopy head n) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      have previous := ih (by omega)
      let curr := runCopy head n
      have run := effect n (by omega)
      have before := setup.append previous
      have atLoop : curr.pc = c.cpu.pc+398#64 := by rw [run.pc,if_neg (by omega : n ≠ 18),pc]
      have span : SizedWindows 8 [29] [30] curr := by
        constructor
        · intro r member off aligned room
          have reg : r = 29#5 := by simpa using member
          subst r
          have cursor : curr.reg 29#5 = (layout c.cpu).work+576#64+BitVec.ofNat 64 (8*n) :=
            run.src.trans (congrArg (·+_) srcPtr)
          rw [cursor]
          apply before.keeps_grant
          apply ready.grants
          have p := congrArg Crypto.Baseline.Region.base (work_slice c.cpu)
          rw [show (layout c.cpu).work = (stackRegion c.cpu).base+BitVec.ofNat 64 672 from p,
            BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add,← BitVec.ofNat_add]
          exact c.readStack _ (by omega) (by change _ ≤ 1504; omega)
        · intro r member off aligned room
          have reg : r = 30#5 := by simpa using member
          subst r
          have cursor : curr.reg 30#5 = (layout c.cpu).destination+BitVec.ofNat 64 (8*n) :=
            run.dst.trans (congrArg (·+_) dstPtr)
          rw [cursor,BitVec.add_assoc,← BitVec.ofNat_add]
          exact before.keeps_grant _ (ready.grants _ (c.writeOutput _ (by omega) (by change _ ≤ 144; omega)))
      have atCopy := before.keeps_placed ready.placed
      have transfer := Path.one atCopy .wrapper result_copy_sites.2.1 atLoop
        (sized_phase_grants span BlsFp12Conjugate.RISCV64.copy_checks.2.2.1)
      have atControl : (runDecoded copyData curr).pc = c.cpu.pc+406#64 := by
        rw [linear_run_pc copyData curr (by decide +kernel),atLoop,BitVec.add_assoc]
        rfl
      have control := Path.one (transfer.keeps_placed atCopy) .wrapper result_copy_sites.2.2 atControl
        (no_windows BlsFp12Conjugate.RISCV64.copy_checks.2.2.2)
      change Path c.cpu head (BlsFp12Conjugate.RISCV64.loopObservations head n ++ observations copyLoop curr)
        (runDecoded copyLoop curr)
      rw [copy_parts,observations_append,Crypto.AES128CTR.RISCV64.run_append]
      exact previous.append (transfer.append control)
  have result := effect 18 (by decide)
  have mem : (resultCopied s).mem = copyWords s.mem (layout c.cpu).destination ((layout c.cpu).work+576#64) 18 := by
    unfold resultCopied
    rw [result.memory,header.memory,srcPtr,dstPtr]
  refine ⟨setup.append (loop 18 (by decide)),⟨?_,?_,?_,?_⟩⟩
  · unfold resultCopied
    rw [result.pc,if_pos rfl,pc,BitVec.add_assoc]; rfl
  · exact result.stack.trans (header.stack.trans ready.stack)
  · rw [mem]
    exact chosen_point s.mem _ _ 0#64 true
  · intro p away
    rw [mem]
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _ c.outputValid p away)

private theorem copy_loop_public {s t : CPU} (same : PublicFlow [0,7,29,30] s t) (n : Nat) :
    BlsFp12Conjugate.RISCV64.loopObservations s n = BlsFp12Conjugate.RISCV64.loopObservations t n ∧
      PublicFlow [0,7,29,30] (runCopy s n) (runCopy t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have check : (publicPath copyLoop [0,7,29,30]).any
        (fun after => ([0,7,29,30] : List Reg).all after.contains) = true := by decide +kernel
    obtain ⟨events,flow⟩ := public_fragment check ih.2
    exact ⟨congrArg₂ List.append ih.1 events,flow⟩

theorem result_copy_public {base : Addr} {a b : Invocation base} {s t : CPU}
    (x : ResultCopyReady a s) (y : ResultCopyReady b t) (address : a.cpu.pc = b.cpu.pc)
    (layoutEq : layout a.cpu = layout b.cpu) : resultCopyTrace s = resultCopyTrace t := by
  have pc := x.pc.trans ((congrArg (·+390#64) address).trans y.pc.symm)
  have sA := result_copy_header s
  have sB := result_copy_header t
  have setup : observations (aesOps resultCopySetup) s = observations (aesOps resultCopySetup) t := by
    change ([ [.fetch s.pc 4], [.fetch (s.pc+4#64) 2], [.fetch (s.pc+4#64+2#64) 2] ] : List (List Access)) =
      [ [.fetch t.pc 4], [.fetch (t.pc+4#64) 2], [.fetch (t.pc+4#64+2#64) 2] ]
    rw [pc]
  have matching : PublicFlow [0,7,29,30] (resultCopyStart s) (resultCopyStart t) := by
    refine ⟨sA.pc.trans ((congrArg (·+8#64) pc).trans sB.pc.symm),?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [reg_zero,reg_zero]
    · change _root_.Eq ((resultCopyStart s).reg 7#5) ((resultCopyStart t).reg 7#5)
      rw [sA.count,sB.count]
    · change (resultCopyStart s).reg 29#5 = (resultCopyStart t).reg 29#5
      rw [sA.src,sB.src,x.stack,y.stack,layoutEq]
    · change (resultCopyStart s).reg 30#5 = (resultCopyStart t).reg 30#5
      rw [sA.dst,sB.dst,x.output,y.output,layoutEq]
  exact congrArg₂ List.append setup (copy_loop_public matching 18).1

end Crypto.BlsG1Add.Standard.RISCV64
