import Proofs.BlsG1AddSelect.RISCVImage
import Proofs.BlsG1Add.RISCVStandardSelectDone

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1AddSelect.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants DataOperand FixedOperands runDecoded run_core data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add (riscvSelectInstructions mask)
open Crypto.BlsG1Add.ARM64 (storeWords infinityWord reads_after_stores writes_after_stores)
open Crypto.BlsG1Add.RISCV64 (exact_iteration iterationCode)
open Crypto.BlsG1Add.Standard.RISCV64 hiding Path scan_path run_probe run_probes fill_path fill_setup_path loop_setup_path
  selected_iteration loop_path selector_ret_path

/- The local entry has only the selector image mapped. Use its already checked
   fragments and value lemmas with a single-image replay instead of the caller's linked path. -/

private theorem scan_grants (compare : Bool) (s : CPU)
    (left : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (right : compare = true → (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (aesOps (scanCode compare)) s := by
  cases compare
  · have one : DataGrants (aesOps ([Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0#64) 4])) s := by
      have seen : (Access.read (s.reg 29#5+0#64) .double).permitted s.mem && true = true := by
        rw [BitVec.add_zero,left]; rfl
      exact ⟨seen,trivial⟩
    exact (data_grants_append _ _ _).mpr ⟨one,DataGrants.no_memory _ _ rfl⟩
  · let reads : List Crypto.Poly1305.RISCV64.Op :=
      [Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0#64) 4,
       Crypto.Poly1305.RISCV64.scalar (.load .double 28 30 0#64) 4]
    have both : DataGrants (aesOps reads) s := by
      apply DataGrants.of_fixed_operands _ _ [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
      intro op present operand decode
      have address : operand ∈ (aesOps reads).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand :=
        List.mem_filterMap.mpr ⟨op,present,decode⟩
      change operand ∈ [⟨false,29#5,0#64,.double⟩, ⟨false,30#5,0#64,.double⟩] at address
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at address
      rcases address with rfl | rfl
      · simpa only [DataOperand.access,BitVec.add_zero] using left
      · simpa only [DataOperand.access,BitVec.add_zero] using right rfl
    exact (data_grants_append _ _ _).mpr ⟨both,DataGrants.no_memory _ _ rfl⟩

theorem scan_path {base : Addr} {s : CPU} {off : Nat} (compare : Bool) (placed : Placement base s)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : checkFragment riscvSelectInstructions off (aesOps (scanCode compare)) = true)
    (counter : s.reg 7#5 = 6#64) (rights : ScanRights compare s) (n : Nat) (bound : n ≤ 6) :
    Path base s (scanTrace compare s n) (scanLoop compare s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    let t := scanLoop compare s k
    have head := ih (by omega)
    have known : ScanFacts compare s t k := scan_facts compare s counter k (by omega)
    have left : (Access.read (t.reg 29#5) .double).permitted t.mem = true := by
      rw [known.left,known.memory]
      exact rights.left ⟨k,by omega⟩
    have right (h : compare = true) : (Access.read (t.reg 30#5) .double).permitted t.mem = true := by
      rw [known.right,if_pos (show compare = true from h),known.memory]
      exact rights.right h ⟨k,by omega⟩
    have pos : t.pc = base + BitVec.ofNat 64 off := by
      rw [known.pc,if_neg (by omega : k ≠ 6),pc]
    have next := Path.one (head.keeps_placed placed) code pos (scan_grants compare t left right)
    have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps (scanCode compare)) (scanLoop compare s k) =
        execute (scanCode compare) (scanLoop compare s k) := run_core _ _
    rw [ran] at next
    exact head.append next

private theorem set_up (p : Probe) (s : CPU) : PreparedProbe p s (runDecoded p.setup s) := by
  have zero := show s.reg 0#5 = 0#64 from reg_zero s
  cases p <;> constructor
  all_goals try intros
  all_goals
    simp [Probe.setup,Probe.operands,Probe.left,Probe.right,Probe.compare,aesOps,runDecoded,Crypto.AES128CTR.RISCV64.Op.step,
      scalar, Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,
      pc_advance,zero,BitVec.add_assoc]
  all_goals try rfl
  all_goals simp_all [Probe.compare]

theorem run_probe {base : Addr} {s : CPU} (p : Probe) (placed : Placement base s)
    (pc : s.pc = base+BitVec.ofNat 64 p.offset) (rights : ProbeRights p s) :
    let t := runDecoded p.setup s
    let done := scanLoop p.compare t 6
    Path base s (observations p.setup s ++ scanTrace p.compare t 6 ++ observations p.finish done) (probeResult p s) := by
  let t := runDecoded p.setup s
  let done := scanLoop p.compare t 6
  have prep := Path.one placed (probe_sites p).1 pc
    (DataGrants.no_memory _ _ (by cases p <;> decide +kernel))
  have ready : PreparedProbe p s t := set_up p s
  have start : t.pc = base+BitVec.ofNat 64 p.scanAt := by
    rw [ready.pc,pc,BitVec.add_assoc,← BitVec.ofNat_add,Probe.scanAt]
  have scanned := scan_path p.compare (prep.keeps_placed placed) start (probe_sites p).2.1 ready.counter
    ⟨fun i => by rw [ready.left,ready.memory]; exact rights.left i,
      fun compare i => by rw [ready.right compare,ready.memory]; exact rights.right compare i⟩ 6 (by decide)
  have known := scan_facts p.compare t ready.counter 6 (by decide)
  have endPC : done.pc = base+BitVec.ofNat 64 p.finishAt := by
    rw [known.pc,if_pos rfl,start,BitVec.add_assoc]
    cases p <;> simp [Probe.compare,Probe.finishAt,Probe.scanAt,Probe.offset]
  have exit := Path.one ((prep.append scanned).keeps_placed placed) (probe_sites p).2.2 endPC
    (DataGrants.no_memory _ _ (by cases p <;> decide +kernel))
  exact (prep.append scanned).append exit

private theorem preserved_probe (p : Probe) (s : CPU) : PublicProbe s (probeResult p s) := by
  have eff := probe_effect p s
  have safes (r : Reg) (rf : r ≠ p.flag) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5)
      (d : r ≠ 28#5) (e : r ≠ 29#5) (f : r ≠ 30#5) := eff.stable r rf a b c d e f
  exact ⟨safes 10#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 11#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 12#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 13#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 2#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 1#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),eff.memory⟩

private theorem public_trans {s t u : CPU} (a : PublicProbe s t) (b : PublicProbe t u) : PublicProbe s u :=
  ⟨b.first.trans a.first,b.second.trans a.second,b.result.trans a.result,b.work.trans a.work,
    b.stack.trans a.stack,b.link.trans a.link,b.mem.trans a.mem⟩

private theorem public_left {s t : CPU} (a : PublicProbe s t) (p : Probe) : p.left t = p.left s := by
  cases p <;> simp [Probe.left,Probe.operands,a.first,a.second,a.work]

private theorem public_right {s t : CPU} (a : PublicProbe s t) (p : Probe) : p.right t = p.right s := by
  cases p <;> simp [Probe.right,Probe.operands,a.first,a.second,a.work]

private theorem public_answer {s t : CPU} (a : PublicProbe s t) (p : Probe) : p.answer t = p.answer s := by
  simp only [Probe.answer,a.mem,public_left a,public_right a]

private theorem public_rights {s t : CPU} (a : PublicProbe s t) (p : Probe) (r : ProbeRights p s) :
    ProbeRights p t := by
  exact ⟨fun i => by rw [public_left a,a.mem]; exact r.left i,
    fun c i => by rw [public_right a,a.mem]; exact r.right c i⟩

theorem run_probes {base : Addr} {s : CPU} (placed : Placement base s) (pc : s.pc = base+6#64)
    (rights : ∀ probe, ProbeRights probe s) :
    Path base s (scanTraceAll s) (scanned s) ∧ PublicProbe s (scanned s) ∧
      (scanned s).pc = base+162#64 ∧
      Masks (scanned s) (Probe.firstZero.answer s) (Probe.secondZero.answer s) (Probe.sameU.answer s) (Probe.sameS.answer s) := by
  let a := probeResult .sameS s
  let b := probeResult .sameU a
  let c := probeResult .secondZero b
  let d := probeResult .firstZero c
  have p := probe_effect .sameS s
  have q := probe_effect .sameU a
  have r := probe_effect .secondZero b
  have f := probe_effect .firstZero c
  have pa : PublicProbe s a := preserved_probe .sameS s
  have pb : PublicProbe s b := public_trans pa (preserved_probe .sameU a)
  have pc' : PublicProbe s c := public_trans pb (preserved_probe .secondZero b)
  have pd : PublicProbe s d := public_trans pc' (preserved_probe .firstZero c)
  have pos1 : a.pc = base+BitVec.ofNat 64 Probe.sameU.offset :=
    by rw [p.pc,pc,BitVec.add_assoc]; rfl
  have pos2 : b.pc = base+BitVec.ofNat 64 Probe.secondZero.offset := by
    have now : b.pc = a.pc+46#64 := q.pc
    rw [now,pos1]
    simp [Probe.offset,BitVec.add_assoc]
  have pos3 : c.pc = base+BitVec.ofNat 64 Probe.firstZero.offset := by
    have now : c.pc = b.pc+32#64 := r.pc
    rw [now,pos2]
    simp [Probe.offset,BitVec.add_assoc]
  have pos4 : d.pc = base+162#64 := by
    have now : d.pc = c.pc+32#64 := f.pc
    rw [now,pos3]
    simp [Probe.offset,BitVec.add_assoc]
  have s1 := run_probe .sameS placed (by simpa [Probe.offset] using pc) (rights .sameS)
  have s2 := run_probe .sameU (s1.keeps_placed placed) pos1 (public_rights pa .sameU (rights .sameU))
  have s3 := run_probe .secondZero (s2.keeps_placed (s1.keeps_placed placed)) pos2 (public_rights pb .secondZero (rights .secondZero))
  have s4 := run_probe .firstZero (s3.keeps_placed (s2.keeps_placed (s1.keeps_placed placed))) pos3 (public_rights pc' .firstZero (rights .firstZero))
  have h1 : d.reg 17#5 = mask (Probe.firstZero.answer s) := by
    rw [show d.reg 17#5 = _ from f.flag,public_answer pc']
  have h2 : d.reg 16#5 = mask (Probe.secondZero.answer s) := by
    rw [show d.reg 16#5 = c.reg 16#5 from f.stable 16#5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), show c.reg 16#5 = _ from r.flag,public_answer pb]
  have h3 : d.reg 15#5 = mask (Probe.sameU.answer s) := by
    have remaining (s : CPU) : (probeResult .firstZero (probeResult .secondZero s)).reg 15#5 = s.reg 15#5 :=
      ((probe_effect .firstZero _).stable 15#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans
      ((probe_effect .secondZero s).stable 15#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    rw [show d.reg 15#5 = b.reg 15#5 from remaining b, show b.reg 15#5 = _ from q.flag,public_answer pa]
  have h4 : d.reg 14#5 = mask (Probe.sameS.answer s) := by
    have x : b.reg 14#5 = a.reg 14#5 :=
      q.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have y : c.reg 14#5 = b.reg 14#5 :=
      r.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have z : d.reg 14#5 = c.reg 14#5 :=
      f.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact z.trans (y.trans (x.trans p.flag))
  exact ⟨((s1.append s2).append s3).append s4,pd,pos4,h1,h2,h3,h4⟩

private theorem fill_word_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (a : (Access.write (s.reg 30#5) .double).permitted s.mem = true)
    (b : (Access.write (s.reg 30#5+48#64) .double).permitted s.mem = true)
    (c : (Access.write (s.reg 30#5+96#64) .double).permitted s.mem = true) :
    DataGrants (aesOps fillWord) s := by
  apply DataGrants.of_fixed_operands _ _ [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
  intro op present operand decoded
  have found : operand ∈ (aesOps fillWord).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand :=
    List.mem_filterMap.mpr ⟨op,present,decoded⟩
  change operand ∈ [⟨false,29#5,0#64,.double⟩,⟨true,30#5,0#64,.double⟩,
    ⟨true,30#5,48#64,.double⟩,⟨true,30#5,96#64,.double⟩] at found
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · simpa only [DataOperand.access,BitVec.add_zero] using read
  · simpa only [DataOperand.access,BitVec.add_zero] using a
  · exact b
  · exact c

private theorem fill_grants {s t : CPU} {k : Nat} (rights : FillRights s) (old : FillFacts s t k) (fits : k < 6) :
    DataGrants (aesOps fillCode) t := by
  have read := rights.poolRead ⟨k,fits⟩
  have rd : (Access.read (t.reg 29#5) .double).permitted t.mem = true := by
    rw [old.pool,old.memory]
    let p := s.reg 29#5+BitVec.ofNat 64 (8 * k)
    change ((p.toNat % 8 == 0) && s.mem.canRead p 8) = true at read
    change ((p.toNat % 8 == 0) &&
      (storeWords (s.reg 30#5) s.mem (fillWrites (poolWord s) k)).canRead p 8) = true
    rw [Bool.and_eq_true] at read ⊢
    exact ⟨read.1,reads_after_stores _ _ _ _ _ read.2⟩
  have wr (j : Nat) (near : j < 18) :
      (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * j)) .double).permitted t.mem = true := by
    rw [old.memory]
    let p := s.reg 30#5+BitVec.ofNat 64 (8 * j)
    have known := rights.store ⟨j,near⟩
    change ((p.toNat % 8 == 0) && (storeWords _ _ _).canWrite p 8) = true
    rw [writes_after_stores]
    exact known
  have a : (Access.write (t.reg 30#5) .double).permitted t.mem = true := old.dst.symm ▸ wr k (by omega)
  have b : (Access.write (t.reg 30#5+48#64) .double).permitted t.mem = true := by
    rw [old.dst,BitVec.add_assoc,show 48#64 = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add,
      show 8 * k+48 = 8 * (k+6) by omega]
    exact wr _ (by omega)
  have c : (Access.write (t.reg 30#5+96#64) .double).permitted t.mem = true := by
    rw [old.dst,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add,
      show 8 * k+96 = 8 * (k+12) by omega]
    exact wr _ (by omega)
  rw [fillCode,aesOps,List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨fill_word_grants _ rd a b c,DataGrants.no_memory _ _ rfl⟩

theorem fill_path {base : Addr} {s : CPU} (placed : Placement base s)
    (pc : s.pc = base+178#64) (rights : FillRights s)
    (count : s.reg 7#5 = 6#64) (n : Nat) (bound : n ≤ 6) :
    Path base s (fillTrace s n) (fillLoop s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    have head := ih (by omega)
    have old := fill_facts s rights count k (by omega)
    have pos : (fillLoop s k).pc = base+178#64 := by
      rw [old.pc,if_neg (by omega : k ≠ 6),pc]
    have path := Path.one (head.keeps_placed placed) exact_fill pos (fill_grants rights old (by omega))
    have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps fillCode) (fillLoop s k) =
        execute fillCode (fillLoop s k) := run_core _ _
    rw [ran] at path
    exact head.append path

theorem fill_setup_path {base : Addr} {s : CPU} (placed : Placement base s) (pc : s.pc = base+162#64) :
    Path base s (observations (aesOps setupFill) s) (execute setupFill s) := by
  have path := Path.one placed setup_sites.1 pc (DataGrants.no_memory _ _ (by decide +kernel))
  have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps setupFill) s =
      execute setupFill s := Crypto.AES128CTR.RISCV64.run_core _ _
  rw [ran] at path
  exact path

theorem loop_setup_path {base : Addr} {s : CPU} (placed : Placement base s) (pc : s.pc = base+204#64) :
    Path base s (observations (aesOps setupLoop) s) (execute setupLoop s) := by
  have path := Path.one placed setup_sites.2 pc (DataGrants.no_memory _ _ (by decide +kernel))
  have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps setupLoop) s =
      execute setupLoop s := Crypto.AES128CTR.RISCV64.run_core _ _
  rw [ran] at path
  exact path

theorem selected_iteration {base : Addr} {s : CPU} (placed : Placement base s)
    (pc : s.pc = base+208#64) (grants : WordGrants s) :
    Path base s (observations (aesOps iterationCode) s) (execute iterationCode s) := by
  have path := Path.one placed exact_iteration pc (iteration_grants s grants)
  rw [run_core] at path
  exact path

theorem loop_path {base : Addr} {s : CPU} (placed : Placement base s) (pc : s.pc = base+208#64)
    {fi si u v : Bool} (rights : SelectionRights s) (counter : s.reg 7#5 = 18#64) (masks : Masks s fi si u v)
    (n : Nat) (bound : n ≤ 18) : Path base s (loopTrace s n) (selectLoop s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    have head := ih (by omega)
    have known := selection_loop s rights counter masks k (by omega)
    have atLoop : (selectLoop s k).pc = base+208#64 := by
      rw [known.pc, if_neg (by omega : k ≠ 18), pc]
    exact head.append (selected_iteration (head.keeps_placed placed) atLoop (loop_rights rights known (by omega)))

theorem selector_ret_path {base : Addr} {s : CPU} (placed : Placement base s)
    (pc : s.pc = base+294#64) :
    Path base s (observations (aesOps selectorReturn) s) (execute selectorReturn s) := by
  have checked : checkFragment riscvSelectInstructions 294 (aesOps selectorReturn) = true := by decide +kernel
  have path := Path.one placed checked pc (DataGrants.no_memory _ _ rfl)
  have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps selectorReturn) s = execute selectorReturn s := run_core _ _
  rw [ran] at path
  exact path

theorem selector_entry_path {base : Addr} {s : CPU}
    (placed : Placement base s) (pc : s.pc = base) :
    Path base s (observations (aesOps selectorEntryCode) s) (selectorBody s) := by
  have here : s.pc = base+BitVec.ofNat 64 0 := by simpa using pc
  have walk := Path.one placed selector_entry_site here (DataGrants.no_memory _ _ (by decide +kernel))
  have model : runDecoded (aesOps selectorEntryCode) s = selectorBody s := run_core _ _
  rwa [model] at walk

end Crypto.BlsG1AddSelect.RISCV64
