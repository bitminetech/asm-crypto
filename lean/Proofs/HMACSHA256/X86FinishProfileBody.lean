import Proofs.HMACSHA256.X86FinishSHAResources

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (memoryBytes32)

structure ProfileFinishBody (fast : Bool) (os : System) (base : Val) (s out : Cpu) (inner : ByteList) (key : HmacKeyBlock)
    (extent : Nat) (authority : Authority) where
  afterInner : Cpu
  header : Cpu
  mask : Cpu
  outerList : Cpu
  innerEvents : List Event
  outerEvents : List Event
  innerCall : runRange (x86Finish os fast) 0x11 4 s = some (profileInnerCall os fast base s)
  innerEntry : FinishSHAEntry fast (x86SHATarget os fast base) (profileInnerCall os fast base s) inner extent authority
  innerHash : FinishSHAExecution fast (x86SHATarget os fast base) (profileInnerCall os fast base s) afterInner inner extent authority innerEvents
  innerResult : FinishSHAResult fast (profileInnerCall os fast base s) afterInner inner
  innerReturn : afterInner.rip = base + 0x21#64
  writeHeader : runRange finish 0x21 3 afterInner = some header
  preparePad : runRange finish 0x3b 1 header = some mask
  writePad : runRange finish 0x45 24 mask = some outerList
  outerCall : runRange (x86Finish os fast) 0xa4 3 outerList = some (profileOuterCall os fast base outerList)
  outerEntry : FinishSHAEntry fast (x86SHATarget os fast base) (profileOuterCall os fast base outerList)
    (hmacOuter key (sha256 inner).2) 120 authority
  outerHash : FinishSHAExecution fast (x86SHATarget os fast base) (profileOuterCall os fast base outerList) out
    (hmacOuter key (sha256 inner).2) 120 authority outerEvents
  outerResult : FinishSHAResult fast (profileOuterCall os fast base outerList) out (hmacOuter key (sha256 inner).2)
  outerListFrame : ∀ p, 88 ≤ (p - afterInner.regs.get .rsp).toNat → outerList.mem.read p = afterInner.mem.read p
  outerListSP : outerList.regs.get .rsp = s.regs.get .rsp
  outerListMac : outerList.regs.get .rbp = s.regs.get .rdx
  afterInnerSP : afterInner.regs.get .rsp = s.regs.get .rsp
  outerReturn : out.rip = base + 0xaf#64
  sp : out.regs.get .rsp = s.regs.get .rsp
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rdx) = (hmacFinish inner key).map UInt8.toBitVec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Both x86-64 hashes are the verified SHA-256 executable. The outer
argument and its bytes come from the decoded HMAC stores and CALL, and
the result uses the original MAC pointer. -/
theorem profile_finish_body (fast : Bool) (os : System) (base : Val) (s : Cpu) (inner : ByteList) (key : HmacKeyBlock)
    (extent : Nat) (authority : Authority) (live : s.ms = none)
    (pc : s.rip = base + 0x11#64)
    (shaCanonical : canonical (x86SHATarget os fast base) = true)
    (returnCanonical : canonical (base + 0xaf#64) = true)
    (bound : inner.bytes.size < 2^61)
    (innerReady : FinishSHAEntry fast (x86SHATarget os fast base) (profileInnerCall os fast base s) inner extent authority)
    (keyAt : ∀ i : Fin 64,
      (profileInnerCall os fast base s).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = key[i.val].toBitVec)
    (keyOffInnerStack : ∀ i : Fin 64,
      ¬ (finishSHAFrame fast (profileInnerCall os fast base s)).Contains (s.regs.get .rsi + BitVec.ofNat 64 i.val))
    (keyOffInnerOutput : ∀ i : Fin 64,
      ¬ (outputRegion (profileInnerCall os fast base s)).Contains (s.regs.get .rsi + BitVec.ofNat 64 i.val))
    (keyOffHeader : ∀ i : Fin 64, 24 ≤
      (s.regs.get .rsi + BitVec.ofNat 64 i.val - s.regs.get .rsp).toNat)
    (keyOffPad : ∀ i : Fin 64, 64 ≤
      (s.regs.get .rsi + BitVec.ofNat 64 i.val - (s.regs.get .rsp + 24#64)).toNat)
    (outerResources : ∀ mid events header mask outer,
      FinishSHAExecution fast (x86SHATarget os fast base) (profileInnerCall os fast base s) mid inner extent authority events →
      FinishSHAResult fast (profileInnerCall os fast base s) mid inner →
      runRange finish 0x21 3 mid = some header →
      runRange finish 0x3b 1 header = some mask →
      runRange finish 0x45 24 mask = some outer →
      outer.regs.get .rsp = s.regs.get .rsp →
      outer.regs.get .rbp = s.regs.get .rdx →
      (∀ p, 88 ≤ (p - s.regs.get .rsp).toNat → outer.mem.read p = mid.mem.read p) →
      FinishSHAResources fast (x86SHATarget os fast base) (profileOuterCall os fast base outer) 120 authority) :
    ∃ out, Nonempty (ProfileFinishBody fast os base s out inner key extent authority) := by
  obtain ⟨_, a1, rbx, rbp, sp, _⟩ := inner_call_registers s
  have inLink : (profileInnerCall os fast base s).mem.readSize .q ((profileInnerCall os fast base s).regs.get .rsp) =
      base + 0x21#64 := by
    let origin := base - BitVec.ofInt 64 finish.offset
    have addr : routineAddress origin finish = base := BitVec.sub_add_cancel _ _
    exact (inner_link origin s (by rw [addr]; exact pc)).trans (congrArg (· + 0x21#64) addr)
  have localCall := profile_finish_inner_call os fast base s live pc shaCanonical
  obtain ⟨mid, es, checked, result⟩ := finish_sha_run fast innerReady
  have midPC := result.pc.trans inLink
  change (profileInnerCall os fast base s).regs.get .rsp = _ at sp
  change (profileInnerCall os fast base s).regs.get .rsi = _ at a1
  have midSP : mid.regs.get .rsp = s.regs.get .rsp := by
    rw [result.stack, sp]
    exact BitVec.sub_add_cancel _ _
  have midKey : mid.regs.get .rbx = s.regs.get .rsi :=
    (result.saved ⟨0, by decide⟩).trans rbx
  have midMac : mid.regs.get .rbp = s.regs.get .rdx :=
    (result.saved ⟨1, by decide⟩).trans rbp
  have keyBytes (i : Fin 64) :
      mid.mem.read (mid.regs.get .rbx + BitVec.ofNat 64 i.val) = key[i.val].toBitVec := by
    rw [midKey, result.frame _ (keyOffInnerOutput i) (keyOffInnerStack i)]
    exact keyAt i
  have digestBytes (i : Fin 32) :
      mid.mem.read (mid.regs.get .rsp + 88#64 + BitVec.ofNat 64 i.val) = (sha256 inner).2[i.val].toBitVec := by
    have d := congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) result.digest
    rw [midSP, ← a1]
    simpa only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map, byteView_read] using d
  obtain ⟨header, mask, list, headerRun, maskRun, listRun, listLive, listSP, listMac, listPC, encoding, preserved⟩ :=
    finish_outer_list mid key (sha256 inner).2 result.live
      (by rw [midKey, midSP]; exact keyOffHeader)
      (by rw [midKey, midSP]; exact keyOffPad)
      keyBytes digestBytes
  have atOuter : list.rip = base + 0xa4#64 := by
    rw [listPC, midPC, BitVec.add_assoc]
    rfl
  have outLink : (profileOuterCall os fast base list).mem.readSize .q ((profileOuterCall os fast base list).regs.get .rsp) =
      base + 0xaf#64 := by
    let origin := base - BitVec.ofInt 64 finish.offset
    have addr : routineAddress origin finish = base := BitVec.sub_add_cancel _ _
    exact (outer_link origin list (by rw [addr]; exact atOuter)).trans (congrArg (· + 0xaf#64) addr)
  have outCall := profile_finish_outer_call os fast base list listLive atOuter shaCanonical
  let outer := hmacOuter key (sha256 inner).2
  have expected := outer_encoding_at_call list key (sha256 inner).2 (by rw [listSP]; exact encoding)
  have outEntry : FinishSHAEntry fast (x86SHATarget os fast base) (profileOuterCall os fast base list) outer 120 authority :=
    finish_sha_entry (outerResources mid es header mask list checked result headerRun maskRun listRun
        (listSP.trans midSP) (listMac.trans midMac) (by simpa only [midSP] using preserved))
      (hmacOuter_layout key (sha256 inner).2) (by change 120 ≤ 120; decide)
      (by change 120 < 2 ^ 64; decide) (by rw [hmacOuter_length]; decide) expected rfl listLive
      (by rw [outLink]; exact returnCanonical)
  obtain ⟨out, fs, finalRun, final⟩ := finish_sha_run fast outEntry
  have ⟨_, a2, outerSP, _⟩ := outer_call_registers list
  change (profileOuterCall os fast base list).regs.get .rsp = _ at outerSP
  change (profileOuterCall os fast base list).regs.get .rsi = _ at a2
  have spOut : out.regs.get .rsp = s.regs.get .rsp := by
    have stack : out.regs.get .rsp = (profileOuterCall os fast base list).regs.get .rsp + 8#64 := final.stack
    rw [stack, outerSP, BitVec.sub_add_cancel, listSP, midSP]
  refine ⟨out, ⟨⟨mid, header, mask, list, es, fs, localCall, innerReady, checked, result, midPC, headerRun, maskRun, listRun,
    outCall, outEntry, finalRun, final, preserved, listSP.trans midSP, listMac.trans midMac, midSP,
    final.pc.trans outLink, spOut, ?_⟩⟩⟩
  rw [hmacFinish_calls inner key bound, ← midMac, ← listMac, ← a2]
  exact final.digest

end Crypto.HMACSHA256.X86_64
