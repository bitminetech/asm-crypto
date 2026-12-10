import Proofs.BlsG1Uncompress.X86CallerInfinityAccess

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset)
open EthLib.Base.ByteOrder (toLE)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem infinity_memory_kept {fast : Bool} {base : Val} {rights : Authority} {o t : Cpu}
    (res : CallerResources fast base rights o) (f : BeforeInfinity o t)
    (pc : t.rip = base + 0x70#64) (g : InfinityAccess base (callerAuthority fast base o rights) t)
    (p : Val) (outside : ¬(callerOutput o).Contains p) : (infinityZ t).mem.read p = t.mem.read p := by
  obtain ⟨xo, xl, xp, yo, yl, _, _, _⟩ := infinity_site_frame pc f.live
  have away (off : Nat) (fits : off + 48 ≤ 144) :
      ¬(copiedRegion (t.regs.get .rbp + BitVec.ofNat 64 off) 6).Contains p := by
    rw [f.checkpoint.output]
    exact fun h => outside (regionSlice_inside _ off 48 res.outputValid fits p h)
  have awayX : ¬(copiedRegion (t.regs.get .rbp) 6).Contains p := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using away 0 (by decide)
  have first := stored_one_outside .infinityX base t f.live pc g.literal g.x g.xLiteral p awayX
  have second := stored_one_outside .infinityY base (infinityX t) xl xp g.literal
    (by change (copiedRegion ((infinityX t).regs.get .rbp + 48#64) 6).Valid; rw [xo]; exact g.y)
    (by change (copiedRegion ((infinityX t).regs.get .rbp + 48#64) 6).Disjoint _; rw [xo]; exact g.yLiteral) p
    (by change ¬(copiedRegion ((infinityX t).regs.get .rbp + 48#64) 6).Contains p; rw [xo]; exact away 48 (by decide))
  have third := zero_output_outside (infinityY t) yl p
    (by rw [yo]; exact g.z) (by rw [yo]; exact away 96 (by decide))
  rw [← byteView_read, ← byteView_read]
  change (byteView (execute zeroCode (infinityY t)).mem).read8 p = _
  unfold Arm64.Memory.read8
  rw [third.trans (second.trans first)]

theorem caller_infinity_finish_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu} {events}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b events t)
    (fa : BeforeInfinity a s) (fb : BeforeInfinity b t)
    (pcA : s.rip = base + 0x70#64) (pcB : t.rip = base + 0x70#64)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (outputEq : a.regs.get .rsi = b.regs.get .rsi)
    (headA : (a.mem.readSize .b (a.regs.get .rdi)) &&& 255#64 = 192#64)
    (headB : (b.mem.readSize .b (b.regs.get .rdi)) &&& 255#64 = 192#64)
    (tailA : callerTailValid a = true) (tailB : callerTailValid b = true)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ es x y, ScheduledSuccess fast base ra a envA es x ∧ ScheduledSuccess fast base rb b envB es y ∧ es.length ≤ events.length + 100 := by
  have ga := caller_infinity_access left fa pcA
  have gb := caller_infinity_access right fb pcB
  have atA := infinity_site_frame pcA fa.live
  have atB := infinity_site_frame pcB fb.live
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨_, stagesA, stagesB, endA, endB, imgA, imgB, storeCount⟩ :=
    profile_paired_infinity_stores fast s t pcA pcB
      (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
      codeA codeB fa.live fb.live (by rw [fa.stack, fb.stack, stackEq])
      (by rw [fa.checkpoint.output, fb.checkpoint.output, outputEq]) ga.writeX gb.writeX ga.writeY gb.writeY ga.writeZ gb.writeZ
  have target := caller_wrapper_target left 0x3d3 (by cases fast <;> decide +kernel)
  obtain ⟨_, jumpA, jumpB, posA, posB, jumpCount⟩ := profile_paired_infinity_jump fast _ _ endA endB imgA imgB
    codeA codeB atA.2.2.2.2.2.2.1 atB.2.2.2.2.2.2.1 target
  have jumpFacts {u : Cpu} (pc : (infinityZ u).rip = base + 0x112#64)
      (live : (infinityZ u).ms = none) :
      (infinityReturn u).regs = (infinityZ u).regs ∧ (infinityReturn u).mem = (infinityZ u).mem ∧
      (infinityReturn u).ms = none := by
    have jump := infinity_jump_effect (infinityZ u) live
      (by rw [pc]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target)
    unfold infinityReturn
    rw [jump]
    exact ⟨rfl, rfl, live⟩
  have ja := jumpFacts endA atA.2.2.2.2.2.2.1
  have jb := jumpFacts endB atB.2.2.2.2.2.2.1
  have spA : (infinityReturn s).regs.get .rsp = a.regs.get .rsp - 264#64 := by rw [ja.1, atA.2.2.2.2.2.1, fa.stack]
  have spB : (infinityReturn t).regs.get .rsp = b.regs.get .rsp - 264#64 := by rw [jb.1, atB.2.2.2.2.2.1, fb.stack]
  have walkA := pa.append (wrapper_in_complete (stagesA.append jumpA))
  have walkB := pb.append (wrapper_in_complete (stagesB.append jumpB))
  have returnA := caller_return_target left walkA spA
  have returnB := caller_return_target right walkB spB
  obtain ⟨_, retA, retB, returnCount⟩ := profile_return_paired fast true (infinityReturn s) (infinityReturn t) posA posB
    (jumpA.keeps_code ⟨codeA.code, codeA.separate⟩ imgA) (jumpB.keeps_code ⟨codeB.code, codeB.separate⟩ imgB)
    codeA codeB ja.2.2 jb.2.2 returnA returnB (by rw [spA, spB, stackEq])
    (return_grants _ true _ ja.2.2 (caller_return_read left spA))
    (return_grants _ true _ jb.2.2 (caller_return_read right spB))
  have result {o u : Cpu} {rights : Authority} {startEvents ready : List Crypto.X86_64.Event}
      (res : CallerResources fast base rights o) (f : BeforeInfinity o u) (pc : u.rip = base + 0x70#64)
      (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base o rights) o startEvents u)
      (walk : LinkedReplay (completeFamily fast base) (callerAuthority fast base o rights) o ready (infinityReturn u))
      (g : InfinityAccess base (callerAuthority fast base o rights) u)
      (jp : (infinityReturn u).mem = (infinityZ u).mem) (live : (infinityReturn u).ms = none)
      (stack : (infinityReturn u).regs.get .rsp = o.regs.get .rsp - 264#64)
      (head : (o.mem.readSize .b (o.regs.get .rdi)) &&& 255#64 = 192#64) (tail : callerTailValid o = true) :
      CallerABI o (infinityReturned u) ∧ (infinityReturned u).regs.get .rax = 0#64 ∧
      Crypto.BlsG1Uncompress.reference (callerEncoded o) = some (callerPoint o (infinityReturned u)) := by
    have keeps (i : Fin 6) : (infinityReturn u).mem.readSize .q (savedBase o + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory o 6).readSize .q (savedBase o + BitVec.ofNat 64 (savedOffset i)) := by
      rw [jp, ← before_output_saved_word res f.checkpoint i]
      apply Mem.readN_congr
      intro j fits
      exact infinity_memory_kept res f pc g _ (fun h => res.stackOutput _ ⟨regionSlice_inside _ 1320 48
        (caller_frame_valid res) (by change _ ≤ 1368; decide) _ (caller_saved_byte res i j fits), h⟩)
    obtain ⟨abi, status⟩ := caller_return_abi res walk stack live keeps true
    have lit := caller_literal_words res path .one (by change 48 ≤ 48; decide)
    have words : (readWords (byteView u.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes =
        toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) := by
      change readWords (byteView u.mem) (base + BitVec.ofNat 64 x86OneDelta) = _ at lit
      rw [lit]; decide +kernel
    have ret : canonical ((infinityZ u).mem.readSize .q (u.regs.get .rsp + 216#64 + 48#64)) = true := by
      rw [show u.regs.get .rsp + 216#64 + 48#64 = o.regs.get .rsp by rw [f.stack]; bv_omega,
        ← jp, caller_link_kept res walk]
      exact res.returnTarget
    have tail' : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
        (ARM64.readMemoryBytes (byteView o.mem) (o.regs.get .rdi))) 1 = true := tail
    have ref := (infinity_return_matches_reference base o u f.live pc head tail' words g.literal g.x g.y g.z
      g.xLiteral g.yLiteral (fun p h x => g.xLiteral p ⟨x, h⟩)
      (fun p h y => g.xy p ⟨h,y⟩) (fun p h z => g.xz p ⟨h,z⟩) (fun p h z => g.yz p ⟨h,z⟩)
      target ret).1
    change Crypto.BlsG1Uncompress.reference (callerEncoded o) =
      some ⟨(readWords (byteView (infinityReturned u).mem) (u.regs.get .rbp)).bytes,
        (readWords (byteView (infinityReturned u).mem) (u.regs.get .rbp + 48#64)).bytes,
        (readWords (byteView (infinityReturned u).mem) (u.regs.get .rbp + 96#64)).bytes⟩ at ref
    rw [f.checkpoint.output] at ref
    exact ⟨abi, status, ref⟩
  obtain ⟨abiA, statusA, refA⟩ := result left fa pcA pa walkA ga ja.2.1 ja.2.2 spA headA tailA
  obtain ⟨abiB, statusB, refB⟩ := result right fb pcB pb walkB gb jb.2.1 jb.2.2 spB headB tailB
  obtain ⟨x, xa⟩ := schedule_success left (walkA.append (wrapper_in_complete retA)) envA abiA statusA refA
  obtain ⟨y, yb⟩ := schedule_success right (walkB.append (wrapper_in_complete retB)) envB abiB statusB refB
  exact ⟨_, x, y, xa, yb, by
    simp only [List.length_append, storeCount, jumpCount, returnCount]
    have bound : (OneSite.code .infinityX).length + (OneSite.code .infinityY).length + zeroCode.length + 1 + 9 ≤ 100 := by decide +kernel
    omega⟩

end Crypto.BlsG1Uncompress.X86_64

