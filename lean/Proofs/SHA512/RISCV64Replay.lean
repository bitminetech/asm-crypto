import Proofs.SHA512.RISCV64Effect

namespace Crypto.SHA512.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op execute execute_append LeafImage LeafGrants SameLeafAddresses
  Replay loaded fetch_loaded checkLeafPath leaf_fragment leaf_fragment_public)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

def leaf : LeafImage := ⟨RISCV64Code, 5#5, 10#5, 64, 72, .double⟩

set_option maxRecDepth 8192 in
theorem path_checked : checkLeafPath leaf 8 middleCode = true := by decide +kernel

def middleEntry (s : CPU) := execute startCode s
def finishEntry (s : CPU) := execute middleCode (middleEntry s)

def startEvents (s : CPU) := [begin0.accesses s, begin1.accesses (begin0.step s)]
def endEvents (s : CPU) :=
  let before := finishEntry s
  [setStatus.accesses before, ret.accesses (setStatus.step before)]

private theorem copy_pc (s : CPU) (i : Nat) : (execute (copyWord i) s).pc = s.pc + 8#64 := by
  change s.pc + 4#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl

private theorem copies_pc (s : CPU) (n : Nat) :
    (execute (copies n) s).pc = s.pc + BitVec.ofNat 64 (8 * n) := by
  induction n with
  | zero => simp [copies, execute]
  | succ n ih =>
    rw [copies, execute_append, copy_pc, ih, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      ← BitVec.ofNat_add]
    exact congrArg (s.pc + ·) (congrArg (BitVec.ofNat 64) (by omega))

theorem finish_pc (s : CPU) : (finishEntry s).pc = s.pc + 76#64 := by
  unfold finishEntry middleCode middleEntry
  rw [execute_append]
  change (zeroCount.step (execute (copies 8) (execute startCode s))).pc = _
  rw [zero_effect, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance, copies_pc, start_effect,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem append_run {base : Addr} {a b c : CPU} {xs ys : List Op} {es fs : List (List Access)}
    (first : Replay RISCV64Code base a xs es b)
    (last : Replay RISCV64Code base b ys fs c) : Replay RISCV64Code base a (xs ++ ys) (es ++ fs) c := by
  induction first with
  | nil => exact last
  | step fetched grants _ ih => exact .step fetched grants (ih last)

private theorem retain_code {base : Addr} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : Replay RISCV64Code base s ops events out)
    (code : loaded RISCV64Code base s) (executable : s.mem.canExec base (byteLength RISCV64Code) = true) :
    loaded RISCV64Code base out ∧ out.mem.canExec base (byteLength RISCV64Code) = true := by
  induction run with
  | nil => exact ⟨code, executable⟩
  | @step s out op tail events _ grants _ ih =>
    have nextExec : (op.step s).mem.canExec base (byteLength RISCV64Code) = true := by
      unfold Arm64.Memory.canExec at *
      rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) _ _ _]
    apply ih _ nextExec
    intro i hi
    have rights := (allPerm_true_iff _ _ _ _).mp executable i hi
    have notWrite : ((s.mem.perm (base + BitVec.ofNat 64 i)).w && !(s.mem.perm (base + BitVec.ofNat 64 i)).x) = false := by
      simp [rights]
    change UInt8.ofBitVec ((op.step s).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [read8_of_cell _ (op.protected_cell s _ grants notWrite)]
    exact code i hi

private theorem execParcel (base : Addr) (s : CPU) (off width : Nat)
    (located : s.pc = base + BitVec.ofNat 64 off) (aligned : base.toNat % 2 = 0)
    (offsetEven : off % 2 = 0) (fit : off + width ≤ byteLength RISCV64Code)
    (executable : s.mem.canExec base (byteLength RISCV64Code) = true) :
    (Access.fetch s.pc width).permitted s.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · rw [located, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [located, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp executable _ (by omega)

set_option maxRecDepth 8192 in
theorem path {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded RISCV64Code base s)
    (grant : LeafGrants leaf base (middleEntry s)) :
    ∃ midEvents, Replay RISCV64Code base (middleEntry s) middleCode midEvents (finishEntry s) ∧
      Replay RISCV64Code base s rvOps (startEvents s ++ midEvents ++ endEvents s) (rvRun s) := by
  let first := begin0.step s
  let before := finishEntry s
  let final := setStatus.step before
  have midMem : (middleEntry s).mem = s.mem := by rw [middleEntry, start_effect]; rfl
  have midCode : loaded RISCV64Code base (middleEntry s) := by
    intro i hi
    change UInt8.ofBitVec ((middleEntry s).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [midMem]
    exact code i hi
  have begin1Code : loaded RISCV64Code base first := by
    intro i hi
    exact code i hi
  have originalExec : s.mem.canExec base (byteLength RISCV64Code) = true := grant.codeExec
  have beginPC : (middleEntry s).pc = base + BitVec.ofNat 64 8 := by
    rw [middleEntry, start_effect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc]
  have begin1PC : first.pc = base + BitVec.ofNat 64 4 := by
    change s.pc + 4#64 = _
    rw [pc]
  have initAt : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  have begin0Fetch := fetch_loaded code initAt (by decide) (show Crypto.Poly1305.RISCV64.decodeAt RISCV64Code 0 = some begin0 by decide +kernel)
  have begin1Fetch := fetch_loaded begin1Code begin1PC (by decide) (show Crypto.Poly1305.RISCV64.decodeAt RISCV64Code 4 = some begin1 by decide +kernel)
  have begin0Grant : (begin0.accesses s).all (Access.permitted s.mem) = true := by
    change (Access.fetch s.pc 4).permitted s.mem && true = true
    rw [execParcel base s 0 4 initAt grant.baseAligned (by decide) (by decide +kernel) originalExec]
    rfl
  have begin1Grant : (begin1.accesses first).all (Access.permitted first.mem) = true := by
    change (Access.fetch first.pc 4).permitted first.mem && true = true
    rw [execParcel base first 4 4 begin1PC grant.baseAligned (by decide) (by decide +kernel) originalExec]
    rfl
  obtain ⟨midEvents, midRun⟩ := leaf_fragment leaf path_checked beginPC midCode grant
  have finishCode := retain_code midRun midCode grant.codeExec
  have finalCode : loaded RISCV64Code base final := by
    intro i hi
    exact finishCode.1 i hi
  have setAt : before.pc = base + BitVec.ofNat 64 76 := by
    rw [show before.pc = _ from finish_pc s, pc]
  have retAt : final.pc = base + BitVec.ofNat 64 78 := by
    change before.pc + 2#64 = _
    rw [setAt, BitVec.add_assoc]
    rfl
  have setFetch := fetch_loaded finishCode.1 setAt (by decide)
    (show Crypto.Poly1305.RISCV64.decodeAt RISCV64Code 76 = some setStatus by decide +kernel)
  have retFetch := fetch_loaded finalCode retAt (by decide)
    (show Crypto.Poly1305.RISCV64.decodeAt RISCV64Code 78 = some ret by decide +kernel)
  have setGrant : (setStatus.accesses before).all (Access.permitted before.mem) = true := by
    change (Access.fetch before.pc 2).permitted before.mem && true = true
    rw [execParcel base before 76 2 setAt grant.baseAligned (by decide) (by decide +kernel) finishCode.2]
    rfl
  have retGrant : (ret.accesses final).all (Access.permitted final.mem) = true := by
    change (Access.fetch final.pc 2).permitted final.mem && true = true
    rw [execParcel base final 78 2 retAt grant.baseAligned (by decide) (by decide +kernel) finishCode.2]
    rfl
  have last : Replay RISCV64Code base before endCode (endEvents s) (execute endCode before) :=
    .step setFetch setGrant (.step retFetch retGrant (.nil _))
  have run : rvRun s = execute endCode before := by
    unfold rvRun before finishEntry middleEntry
    rw [code_parts, execute_append, execute_append]
  refine ⟨midEvents, midRun, ?_⟩
  rw [run, code_parts]
  exact .step begin0Fetch begin0Grant (.step begin1Fetch begin1Grant (append_run midRun last))

theorem trace {base : Addr} {s t : CPU} {es fs : List (List Access)}
    (one : Replay RISCV64Code base (middleEntry s) middleCode es (finishEntry s))
    (other : Replay RISCV64Code base (middleEntry t) middleCode fs (finishEntry t))
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (state : buffer s = buffer t) (link : s.reg 1#5 = t.reg 1#5) :
    startEvents s ++ es ++ endEvents s = startEvents t ++ fs ++ endEvents t := by
  have ready : SameLeafAddresses leaf (middleEntry s) (middleEntry t) := by
    unfold middleEntry
    rw [start_effect, start_effect]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [pc]
    · simpa using link
    · simpa using sp
    · simpa [leaf, LeafImage.target, buffer] using state
    · simp [leaf, LeafImage.source, pool, pc]
  have first : startEvents s = startEvents t := by
    change [Access.fetch s.pc 4] :: [Access.fetch (s.pc + 4#64) 4] :: [] = _
    rw [pc]
    rfl
  have last : endEvents s = endEvents t := by
    change [Access.fetch (finishEntry s).pc 2] :: [Access.fetch ((finishEntry s).pc + 2#64) 2] :: [] =
      [Access.fetch (finishEntry t).pc 2] :: [Access.fetch ((finishEntry t).pc + 2#64) 2] :: []
    rw [finish_pc, finish_pc, pc]
  rw [first, last, leaf_fragment_public leaf one other ready path_checked]

end Crypto.SHA512.RISCV64
