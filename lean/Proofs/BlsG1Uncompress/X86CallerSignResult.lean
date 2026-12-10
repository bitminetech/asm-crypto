import Proofs.BlsG1Uncompress.X86CallerSign

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

theorem caller_sign_target {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (res : CallerResources fast base rights s) : canonical (afterCubeTarget base .sign) = true := by
  cases fast
  · exact signStandard_target res
  · exact signADX_target res

theorem caller_root_bound {x y : Nat} (root : Crypto.BlsFpSqrt.reference x = some y) : y < modulus := by
  unfold Crypto.BlsFpSqrt.reference at root
  generalize EthLib.Cryptography.Bls.Fp.sqrt (Crypto.BlsFp6Mul.toFp x) = result at root
  cases result with
  | error reason => cases root
  | ok value =>
    change some (Crypto.BlsFp6Mul.fromFp value) = some y at root
    exact (Option.some.inj root) ▸ Crypto.BlsFpSqrt.fromFp_canonical value

theorem caller_root_eq {a b : Cpu} (encoded : callerEncoded a = callerEncoded b) :
    callerRoot a = callerRoot b := by
  unfold callerRoot callerX maskedCallerEncoded
  rw [encoded]

theorem caller_sign_inputs {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu} {n : Nat}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (validA : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < modulus)
    (root : callerRoot a = some n) :
    ∃ sa sb events, let site := AfterCubeSite.sign
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events (site.enter sa) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events (site.enter sb) ∧
      AfterCubeEdge site base sa (site.enter sa) ∧ AfterCubeEdge site base sb (site.enter sb) ∧
      BeforeOutput a sa ∧ BeforeOutput b sb ∧
      sa.regs.get .rsp = a.regs.get .rsp - 264#64 ∧ sb.regs.get .rsp = b.regs.get .rsp - 264#64 ∧
      (readLimbs sa.mem (sa.regs.get .rsp)).value = callerX a ∧
      (readLimbs sb.mem (sb.regs.get .rsp)).value = callerX b ∧
      (readLimbs sa.mem (sa.regs.get .rsp + 48#64)).value = n ∧
      (readLimbs sb.mem (sb.regs.get .rsp + 48#64)).value = n ∧ events.length ≤ 552604 := by
  obtain ⟨x, y, _, pa, pb, fa, fb, rootCount⟩ := caller_root_paired left right stackEq inputEq header encoded compressed finite validA
  have rootB : callerRoot b = some n := (caller_root_eq encoded).symm.trans root
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨_, ra, rb, za, zb, statusCount⟩ := status_paired fast .sqrt x y fa.pc fb.pc fa.live fb.live
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
    (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB (caller_wrapper_target left 0x3ea (by cases fast <;> decide +kernel))
  have statusA : x.regs.get .rax = 0#64 := by rw [fa.status, root]; rfl
  have statusB : y.regs.get .rax = 0#64 := by rw [fb.status, rootB]; rfl
  have atA : (Crypto.ChaCha20.X86_64.execute (StatusSite.path .sqrt) x).rip = base + 0x1fd#64 := by
    rw [za.pc, statusA, if_pos (show (0#64 : Val) = 0 by rfl), fa.pc, BitVec.add_assoc]; rfl
  have atB : (Crypto.ChaCha20.X86_64.execute (StatusSite.path .sqrt) y).rip = base + 0x1fd#64 := by
    rw [zb.pc, statusB, if_pos (show (0#64 : Val) = 0 by rfl), fb.pc, BitVec.add_assoc]; rfl
  have spA : (Crypto.ChaCha20.X86_64.execute (StatusSite.path .sqrt) x).regs.get .rsp = a.regs.get .rsp - 264#64 := by
    rw [za.registers, fa.stack]
  have spB : (Crypto.ChaCha20.X86_64.execute (StatusSite.path .sqrt) y).regs.get .rsp = b.regs.get .rsp - 264#64 := by
    rw [zb.registers, fb.stack]
  obtain ⟨evs, aEntry, bEntry, aEdge, bEdge, setupCount⟩ := caller_after_setup .sign left right
    (pa.append (wrapper_in_complete ra)) (pb.append (wrapper_in_complete rb))
    atA atB za.live zb.live spA spB stackEq (caller_sign_target left)
  refine ⟨_, _, evs, aEntry, bEntry, aEdge, bEdge, ?_, ?_, spA, spB,
    by rw [za.registers, za.memory, fa.retained], by rw [zb.registers, zb.memory, fb.retained],
    by rw [za.registers, za.memory, fa.value _ root], by rw [zb.registers, zb.memory, fb.value _ rootB],
    by simp only [List.length_append] at setupCount; omega⟩
  · exact fa.checkpoint.advance (by rw [za.registers]) (by rw [za.registers]) (fun p _ => by rw [za.memory])
  · exact fb.checkpoint.advance (by rw [zb.registers]) (by rw [zb.registers]) (fun p _ => by rw [zb.memory])

theorem caller_sign_loaded_input {fast : Bool} {base : Val} {rights : Authority} {orig s t : Cpu}
    (res : CallerResources fast base rights orig) (edge : AfterCubeEdge .sign base s t)
    (sp : s.regs.get .rsp = orig.regs.get .rsp - 264#64) :
    readLimbs t.mem (t.regs.get .rdi) = readLimbs s.mem (s.regs.get .rsp + 48#64) := by
  have geo := caller_sign_regions sp edge
  have readPtr : t.regs.get .rdi = s.regs.get .rsp + 48#64 := edge.left
  have conf := caller_frame_valid res
  have link : Region.mk (s.regs.get .rsp - 8#64) 8 = regionSlice (callerFrame orig) 1096 8 := by
    rw [← edge.stack]; exact geo.2.2.2.2
  rw [← readPtr]
  apply limbs_agree
  · rw [geo.1]; exact regionSlice_valid _ _ _ conf (by change _ ≤ 1368; decide)
  · intro p h
    rw [edge.memory]
    apply write_link_frame
    · rw [link]; exact regionSlice_valid _ _ _ conf (by change _ ≤ 1368; decide)
    · intro hit
      rw [link] at hit
      rw [geo.1] at h
      exact regionSlices_disjoint _ 1096 8 1152 48 conf (by decide) (by change _ ≤ 1368; decide) _ ⟨hit, h⟩

private theorem sign_words_bytes (w : Words) (n : Nat) (h : w.value = n) : w.bytes = toLE 48 n := by
  have eq := congrArg (toLE 48) h
  rw [← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE] at eq
  exact eq

structure CallerSignFacts (base : Val) (s out : Cpu) (n : Nat) : Prop where
  pc : out.rip = base + 0x20f#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  checkpoint : BeforeOutput s out
  x : (readLimbs out.mem (out.regs.get .rsp)).value = callerX s
  y : (readLimbs out.mem (out.regs.get .rsp + 48#64)).value = n
  sign : out.mem.readSize .q (out.regs.get .rsp + 192#64) = Crypto.BlsFpSignBit.reference (toLE 48 n)

private theorem caller_sign_result {fast : Bool} {base : Val} {rights : Authority} {orig s entry out : Cpu} {n : Nat}
    (res : CallerResources fast base rights orig) (edge : AfterCubeEdge .sign base s entry)
    (sp : s.regs.get .rsp = orig.regs.get .rsp - 264#64)
    (prior : BeforeOutput orig s)
    (rbp : out.regs.get .rbp = entry.regs.get .rbp)
    (r12 : out.regs.get .r12 = entry.regs.get .r12)
    (x : (readLimbs s.mem (s.regs.get .rsp)).value = callerX orig)
    (y : (readLimbs s.mem (s.regs.get .rsp + 48#64)).value = n)
    (preserve : ∀ p, ¬(Region.mk (entry.regs.get .rsp - 280#64) 280).Contains p →
      ¬(Region.mk (entry.regs.get .rsi) 8).Contains p → out.mem.read p = entry.mem.read p)
    (ret : out.rip = entry.mem.readSize .q (entry.regs.get .rsp))
    (stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64) (live : out.ms = none)
    (sign : out.mem.readSize .q (entry.regs.get .rsi) =
      Crypto.BlsFpSignBit.reference (readLimbs entry.mem (entry.regs.get .rdi)).bytes) :
    CallerSignFacts base orig out n := by
  have geo := caller_sign_regions sp edge
  have conf := caller_frame_valid res
  have link : Region.mk (s.regs.get .rsp - 8#64) 8 = regionSlice (callerFrame orig) 1096 8 := by
    rw [← edge.stack]; exact geo.2.2.2.2
  have keep (off : Nat) (after : 1104 ≤ off) (before : off + 48 ≤ 1296) (v : Val)
      (range : Region.mk v 48 = regionSlice (callerFrame orig) off 48) :
      readLimbs out.mem v = readLimbs s.mem v := by
    have fit : off + 48 ≤ (callerFrame orig).bytes := by change off + 48 ≤ 1368; omega
    apply limbs_agree
    · rw [range]; exact regionSlice_valid _ _ _ conf fit
    · intro p h
      rw [range] at h
      have awayFrame : ¬(Region.mk (entry.regs.get .rsp - 280#64) 280).Contains p := by
        rw [geo.2.2.2.1]
        intro hp
        exact regionSlices_disjoint _ 816 280 off 48 conf (by omega) fit _ ⟨hp, h⟩
      have awayOutput : ¬(Region.mk (entry.regs.get .rsi) 8).Contains p := by
        rw [geo.2.1]
        intro hp
        exact regionSlices_disjoint _ off 48 1296 8 conf before (by change _ ≤ 1368; decide) _ ⟨h, hp⟩
      rw [preserve p awayFrame awayOutput, edge.memory]
      apply write_link_frame
      · rw [link]; exact regionSlice_valid _ _ _ conf (by change _ ≤ 1368; decide)
      · rw [link]; intro hit
        exact regionSlices_disjoint _ 1096 8 off 48 conf after fit _ ⟨hit, h⟩
  have ys : Region.mk (s.regs.get .rsp + 48#64) 48 = regionSlice (callerFrame orig) 1152 48 := by
    rw [← show entry.regs.get .rdi = s.regs.get .rsp + 48#64 from edge.left]
    exact geo.1
  have xs : Region.mk (s.regs.get .rsp) 48 = regionSlice (callerFrame orig) 1104 48 := by
    rw [sp, regionSlice]
    congr 1
    change orig.regs.get .rsp - 264#64 = orig.regs.get .rsp - 1368#64 + 1104#64
    bv_omega
  have stk : out.regs.get .rsp = s.regs.get .rsp := by rw [stack, edge.stack]; bv_omega
  refine ⟨?_, stk.trans sp, live, ?_, ?_, ?_, ?_⟩
  · rw [ret, edge.stack, edge.memory, Crypto.X86_64.read64_write64]; rfl
  · refine prior.advance (rbp.trans edge.rbp) (r12.trans edge.r12) ?_
    intro p safe
    have scratch : ¬(Region.mk (entry.regs.get .rsp - 280#64) 280).Contains p := by
      rw [geo.2.2.2.1]
      exact fun hit => safe (caller_local_slice res 816 280 (by decide) p hit)
    have output : ¬(Region.mk (entry.regs.get .rsi) 8).Contains p := by
      rw [geo.2.1]
      exact fun hit => safe (caller_local_slice res 1296 8 (by decide) p hit)
    rw [preserve p scratch output, edge.memory]
    exact caller_local_link res sp _ _ p safe
  · rw [stk, keep 1104 (by decide) (by decide) _ xs, x]
  · rw [stk, keep 1152 (by decide) (by decide) _ ys, y]
  · rw [stk, ← show entry.regs.get .rsi = s.regs.get .rsp + 192#64 from edge.right, sign,
      caller_sign_loaded_input res edge sp, sign_words_bytes _ _ y]

section
open Crypto.BlsFpSignBit.X86_64.StandardCall
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack)

private theorem sign_observations_length (ops : List Instr) (s : Cpu) :
    (Crypto.HMACSHA256.X86_64.rangeEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]

theorem caller_sign_standard_paired {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {events} {n : Nat}
    (left : CallerResources false base rightsA a) (right : CallerResources false base rightsB b)
    (pa : LinkedReplay (completeFamily false base) (callerAuthority false base a rightsA) a events (AfterCubeSite.sign.enter s))
    (pb : LinkedReplay (completeFamily false base) (callerAuthority false base b rightsB) b events (AfterCubeSite.sign.enter t))
    (ea : AfterCubeEdge .sign base s (AfterCubeSite.sign.enter s))
    (eb : AfterCubeEdge .sign base t (AfterCubeSite.sign.enter t))
    (spa : s.regs.get .rsp = a.regs.get .rsp - 264#64) (spb : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (priorA : BeforeOutput a s) (priorB : BeforeOutput b t)
    (xa : (readLimbs s.mem (s.regs.get .rsp)).value = callerX a)
    (xb : (readLimbs t.mem (t.regs.get .rsp)).value = callerX b)
    (ya : (readLimbs s.mem (s.regs.get .rsp + 48#64)).value = n)
    (yb : (readLimbs t.mem (t.regs.get .rsp + 48#64)).value = n)
    (bound : n < modulus) :
    ∃ x y steps,
      LinkedReplay (completeFamily false base) (callerAuthority false base a rightsA) a steps x ∧
      LinkedReplay (completeFamily false base) (callerAuthority false base b rightsB) b steps y ∧
      CallerSignFacts base a x n ∧ CallerSignFacts base b y n ∧ steps.length ≤ events.length + 10000 := by
  let sa := AfterCubeSite.sign.enter s
  let sb := AfterCubeSite.sign.enter t
  have goodA : (readLimbs sa.mem (sa.regs.get .rdi)).value < modulus := by
    rw [caller_sign_loaded_input left ea spa, ya]; exact bound
  have goodB : (readLimbs sb.mem (sb.regs.get .rdi)).value < modulus := by
    rw [caller_sign_loaded_input right eb spb, yb]; exact bound
  let ca := callerStandardSign left spa ea pa goodA
  let cb := callerStandardSign right spb eb pb goodB
  have cpua : ca.cpu = sa := rfl
  have cpub : cb.cpu = sb := rfl
  have sameSp : s.regs.get .rsp = t.regs.get .rsp := by rw [spa, spb, sameStack]
  have same : SamePublic ca cb := by
    unfold SamePublic
    rw [cpua, cpub]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change sa.regs.get .rsp = sb.regs.get .rsp
      rw [ea.stack, eb.stack, sameSp]
    · change sa.regs.get .rdi = sb.regs.get .rdi
      rw [ea.left, eb.left, sameSp]
    · change sa.regs.get .rsi = sb.regs.get .rsi
      rw [ea.right, eb.right]
      unfold AfterCubeSite.rightAddress
      rw [sameSp]
    · change sa.mem.readSize .q (sa.regs.get .rsp) = sb.mem.readSize .q (sb.regs.get .rsp)
      rw [ea.stack, eb.stack, ea.memory, eb.memory]
      simp only [Crypto.X86_64.read64_write64]
  obtain ⟨fA, mA, bA, runA⟩ := ca.native_path
  obtain ⟨fB, mB, bB, runB⟩ := cb.native_path
  have linkedA := runA.linked
  have linkedB := runB.linked
  rw [← public_trace same runA runB] at linkedB
  have frameA (p : Val) (h : ¬(Region.mk (sa.regs.get .rsp - 280#64) 280).Contains p)
      (o : ¬(Region.mk (sa.regs.get .rsi) 8).Contains p) :
      (finished ca).mem.read p = sa.mem.read p :=
    linkedA.keeps_unwritable _ (fun w => (ca.permissions.write _ w).elim h o)
  have frameB (p : Val) (h : ¬(Region.mk (sb.regs.get .rsp - 280#64) 280).Contains p)
      (o : ¬(Region.mk (sb.regs.get .rsi) 8).Contains p) :
      (finished cb).mem.read p = sb.mem.read p :=
    linkedB.keeps_unwritable _ (fun w => (cb.permissions.write _ w).elim h o)
  have ra := ca.return_facts runA.result
  have rb := cb.return_facts runB.result
  have keepA : CallerSignFacts base a (finished ca) n := caller_sign_result left ea spa priorA (ra.saved 1) (ra.saved 2) xa ya frameA
    ra.pc ra.stack ra.live (ca.signed_word runA.result)
  have keepB : CallerSignFacts base b (finished cb) n := caller_sign_result right eb spb priorB (rb.saved 1) (rb.saved 2) xb yb frameB
    rb.pc rb.stack rb.live (cb.signed_word runB.result)
  have liftedA : LinkedReplay (signFamily false base) (callerAuthority false base a rightsA) sa _ (finished ca) :=
    linkedA.weakenPermissions (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  have liftedB : LinkedReplay (signFamily false base) (callerAuthority false base b rightsB) sb _ (finished cb) :=
    linkedB.weakenPermissions (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  exact ⟨_, _, _, pa.append (((liftedA.sumLeft _).sumRight _).sumRight _),
    pb.append (((liftedB.sumLeft _).sumRight _).sumRight _), keepA, keepB, by
      simp only [List.length_append]
      have count : (Crypto.BlsFpSignBit.X86_64.StandardCall.events ca fA mA bA).length ≤ 10000 := by
        simp only [Crypto.BlsFpSignBit.X86_64.StandardCall.events, List.length_append,
          List.length_singleton, sign_observations_length, runA.child.wrapper.event_count,
          runA.child.inner.event_count, runA.child.tail.event_count]
        decide +kernel
      omega⟩

end

section
open Crypto.BlsFpSignBit.X86_64.ADX
open Crypto.BlsFpCanonical.X86_64.ADX (stack)

theorem caller_sign_adx_paired {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {events} {n : Nat}
    (left : CallerResources true base rightsA a) (right : CallerResources true base rightsB b)
    (pa : LinkedReplay (completeFamily true base) (callerAuthority true base a rightsA) a events (AfterCubeSite.sign.enter s))
    (pb : LinkedReplay (completeFamily true base) (callerAuthority true base b rightsB) b events (AfterCubeSite.sign.enter t))
    (ea : AfterCubeEdge .sign base s (AfterCubeSite.sign.enter s))
    (eb : AfterCubeEdge .sign base t (AfterCubeSite.sign.enter t))
    (spa : s.regs.get .rsp = a.regs.get .rsp - 264#64) (spb : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (priorA : BeforeOutput a s) (priorB : BeforeOutput b t)
    (xa : (readLimbs s.mem (s.regs.get .rsp)).value = callerX a)
    (xb : (readLimbs t.mem (t.regs.get .rsp)).value = callerX b)
    (ya : (readLimbs s.mem (s.regs.get .rsp + 48#64)).value = n)
    (yb : (readLimbs t.mem (t.regs.get .rsp + 48#64)).value = n)
    (bound : n < modulus) :
    ∃ x y steps,
      LinkedReplay (completeFamily true base) (callerAuthority true base a rightsA) a steps x ∧
      LinkedReplay (completeFamily true base) (callerAuthority true base b rightsB) b steps y ∧
      CallerSignFacts base a x n ∧ CallerSignFacts base b y n ∧ steps.length ≤ events.length + 10000 := by
  let sa := AfterCubeSite.sign.enter s
  let sb := AfterCubeSite.sign.enter t
  have goodA : (readLimbs sa.mem (sa.regs.get .rdi)).value < modulus := by
    rw [caller_sign_loaded_input left ea spa, ya]; exact bound
  have goodB : (readLimbs sb.mem (sb.regs.get .rdi)).value < modulus := by
    rw [caller_sign_loaded_input right eb spb, yb]; exact bound
  let ca := callerADXSign left spa ea pa goodA
  let cb := callerADXSign right spb eb pb goodB
  have cpua : ca.cpu = sa := rfl
  have cpub : cb.cpu = sb := rfl
  have sameSp : s.regs.get .rsp = t.regs.get .rsp := by rw [spa, spb, sameStack]
  have same : SamePublic ca cb := by
    unfold SamePublic
    rw [cpua, cpub]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change sa.regs.get .rsp = sb.regs.get .rsp
      rw [ea.stack, eb.stack, sameSp]
    · change sa.regs.get .rdi = sb.regs.get .rdi
      rw [ea.left, eb.left, sameSp]
    · change sa.regs.get .rsi = sb.regs.get .rsi
      rw [ea.right, eb.right]
      unfold AfterCubeSite.rightAddress
      rw [sameSp]
    · change sa.mem.readSize .q (sa.regs.get .rsp) = sb.mem.readSize .q (sb.regs.get .rsp)
      rw [ea.stack, eb.stack, ea.memory, eb.memory]
      simp only [Crypto.X86_64.read64_write64]
  obtain ⟨fA, mA, bA, runA⟩ := ca.native_path
  obtain ⟨fB, mB, bB, runB⟩ := cb.native_path
  have linkedA := runA.linked
  have linkedB := runB.linked
  rw [← public_trace same runA runB] at linkedB
  have frameA (p : Val) (h : ¬(Region.mk (sa.regs.get .rsp - 280#64) 280).Contains p)
      (o : ¬(Region.mk (sa.regs.get .rsi) 8).Contains p) :
      (finished ca).mem.read p = sa.mem.read p :=
    linkedA.keeps_unwritable _ (fun w => (ca.permissions.write _ w).elim h o)
  have frameB (p : Val) (h : ¬(Region.mk (sb.regs.get .rsp - 280#64) 280).Contains p)
      (o : ¬(Region.mk (sb.regs.get .rsi) 8).Contains p) :
      (finished cb).mem.read p = sb.mem.read p :=
    linkedB.keeps_unwritable _ (fun w => (cb.permissions.write _ w).elim h o)
  have ra := ca.return_facts runA.result
  have rb := cb.return_facts runB.result
  have keepA : CallerSignFacts base a (finished ca) n := caller_sign_result left ea spa priorA (ra.saved 1) (ra.saved 2) xa ya frameA
    ra.pc ra.stack ra.live (ca.signed_word runA.result)
  have keepB : CallerSignFacts base b (finished cb) n := caller_sign_result right eb spb priorB (rb.saved 1) (rb.saved 2) xb yb frameB
    rb.pc rb.stack rb.live (cb.signed_word runB.result)
  have liftedA : LinkedReplay (signFamily true base) (callerAuthority true base a rightsA) sa _ (finished ca) :=
    linkedA.weakenPermissions (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  have liftedB : LinkedReplay (signFamily true base) (callerAuthority true base b rightsB) sb _ (finished cb) :=
    linkedB.weakenPermissions (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  exact ⟨_, _, _, pa.append (((liftedA.sumLeft _).sumRight _).sumRight _),
    pb.append (((liftedB.sumLeft _).sumRight _).sumRight _), keepA, keepB, by
      simp only [List.length_append]
      have count : (Crypto.BlsFpSignBit.X86_64.ADX.events ca fA mA bA).length ≤ 10000 := by
        simp only [Crypto.BlsFpSignBit.X86_64.ADX.events, List.length_append,
          List.length_singleton, sign_observations_length, runA.child.wrapper.event_count,
          runA.child.inner.event_count, runA.child.tail.event_count]
        decide +kernel
      omega⟩

end

theorem caller_signed_root_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu} {n : Nat}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (validA : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < modulus)
    (root : callerRoot a = some n) :
    ∃ x y steps,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a steps x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b steps y ∧
      CallerSignFacts base a x n ∧ CallerSignFacts base b y n ∧ steps.length ≤ 562604 := by
  obtain ⟨s, t, _, pa, pb, ea, eb, priorA, priorB, spa, spb, xa, xb, ya, yb, prefixCount⟩ :=
    caller_sign_inputs left right stackEq inputEq header encoded compressed finite validA root
  cases fast
  · obtain ⟨x, y, es, l, r, fa, fb, count⟩ :=
      caller_sign_standard_paired left right pa pb ea eb spa spb stackEq priorA priorB xa xb ya yb (caller_root_bound root)
    exact ⟨x, y, es, l, r, fa, fb, by omega⟩
  · obtain ⟨x, y, es, l, r, fa, fb, count⟩ :=
      caller_sign_adx_paired left right pa pb ea eb spa spb stackEq priorA priorB xa xb ya yb (caller_root_bound root)
    exact ⟨x, y, es, l, r, fa, fb, by omega⟩

end Crypto.BlsG1Uncompress.X86_64

