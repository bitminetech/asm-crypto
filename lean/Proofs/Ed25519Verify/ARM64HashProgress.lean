import Proofs.Ed25519Verify.ARM64HashPair
import Proofs.Ed25519Verify.ARM64PrefixPair

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Hash.ARM64 (LinkProfile HashPublic countRegion linkedProgram shaRegion)
open Crypto.Ed25519.Sign.ARM64 (HashLink HashMessage)
open Crypto.Reference (ByteList)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)

structure HashImages (profile : LinkProfile) (base : BitVec 64) (text : Region) (root : State) : Prop where
  linked : HashLink profile (hashBase base) (root.sp - 128#64) root.mem
  wrapperValid : (⟨hashBase base, (linkedProgram profile (hashBase base)).code.length⟩ : Region).Valid
  wrapperInside : ∀ p, (⟨hashBase base, (linkedProgram profile (hashBase base)).code.length⟩ : Region).Contains p →
    text.Contains p
  shaInside : ∀ p, (shaRegion profile (hashBase base)).Contains p → text.Contains p
  count : ∀ p, (⟨base + 0x2c8#64, 8⟩ : Region).Contains p → text.Contains p
  countValid : (⟨base + 0x2c8#64, 8⟩ : Region).Valid
  countRead : ∀ p, (⟨base + 0x2c8#64, 8⟩ : Region).Contains p → root.mem.canRead p 1 = true
  countValue : root.mem.read64 (base + 0x2c8#64) = 64#64

private theorem hashArguments {base before entry} (d : ChildArgs .hash base before entry)
    {scope root off} (c : RootCursor base scope root before off) :
    entry.readReg64 .x0 = entry.sp + 448#64 ∧ entry.readReg64 .x1 = base + 0x2c8#64 ∧
      entry.readReg64 .x2 = root.readReg64 .x1 ∧ entry.readReg64 .x3 = entry.sp + 384#64 ∧
      entry.readReg64 .lr = base + 164#64 := by
  have a := congrArg Prod.fst d.regs
  have b := congrArg (fun v => v.2.1) d.regs
  have e := congrArg (fun v => v.2.2) d.regs
  exact ⟨a.trans (congrArg (· + 448#64) d.sp.symm), b, e.trans c.registers.2.1,
    (d.digest rfl).trans (congrArg (· + 384#64) d.sp.symm), d.link⟩

private theorem prefixPreserved {base scope root s t x y}
    (a : RootCursor base scope root s x) (b : RootCursor base scope root t y)
    (privateStack : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p)
    (keep : SameCellsOn scope.protected s.mem t.mem) (pref : PrefixCopied root s) :
    PrefixCopied root t :=
  ⟨(a.fieldStable b privateStack (offset := 448) (by decide) (fun p own => (keep p own).symm)).trans pref.r,
   (a.fieldStable b privateStack (offset := 480) (by decide) (fun p own => (keep p own).symm)).trans pref.a⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private def ready {profile base text scope root entry msg extent}
    (q : PreludeInput base scope root text) (c : RootCursor base scope root entry 576)
    (images : HashImages profile base text root) (pref : PrefixCopied root entry)
    (input : HashMessage root.mem (root.readReg64 .x1) (root.sp - 128#64) msg extent)
    (held : RootRead scope root ⟨root.readReg64 .x1, extent⟩)
    (p : entry.readReg64 .x0 = entry.sp + 448#64) (n : entry.readReg64 .x1 = base + 0x2c8#64)
    (m : entry.readReg64 .x2 = root.readReg64 .x1) (out : entry.readReg64 .x3 = entry.sp + 384#64)
    (link : entry.readReg64 .lr = base + 164#64) :
    HashReady profile base scope root entry := by
  let area : Region := ⟨base + 0x2c8#64, 8⟩
  have countArea : countRegion entry = area := by exact congrArg (fun p => (⟨p, 8⟩ : Region)) n
  have length : RootRead scope root area :=
    ⟨images.countValid, fun a h => q.textOwned a (images.count a h),
      fun a h => q.textApart a ⟨h.1, images.count a h.2⟩, images.countRead⟩
  have readCount : HashCount entry root.sp := by
    refine ⟨countArea.symm ▸ length.valid, countArea.symm ▸ length.outside,
      countArea.symm ▸ length.current c, ?_⟩
    rw [n, ← images.countValue]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have h := caller_region_contains_offset area length.valid i.val i.isLt
    exact c.externalCells _ (length.owns _ h) (fun stack => length.outside _ ⟨stack, h⟩)
  have readMessage : HashMessage entry.mem (entry.readReg64 .x2) (root.sp - 128#64) msg extent := by
    rw [m]
    exact input.transfer (fun a h => c.externalCells a (held.owns a h) (fun stack => held.outside a ⟨stack, h⟩))
  have stable (a : BitVec 64) (h : text.Contains a) : entry.mem.cells a = root.mem.cells a :=
    c.externalCells a (q.textOwned a h) (fun stack => q.textApart a ⟨stack, h⟩)
  have linked := images.linked.transfer (fun a h => stable a (images.wrapperInside a h)) images.wrapperValid
    (fun a h => stable a (images.shaInside a h))
  have owns : HashReadScope profile base scope entry extent :=
    ⟨fun a h => length.owns a (countArea ▸ h), fun a h => held.owns a
      ((congrArg (fun p => (⟨p, extent⟩ : Region)) m) ▸ h),
      fun a h => q.textOwned a (images.wrapperInside a h), fun a h => q.textOwned a (images.shaInside a h)⟩
  exact hashReady c q ⟨c.sp, c.stack, p, out⟩ (pref.at_register p) readCount readMessage linked owns link

def digestAt (s : State) (p : BitVec 64) : Vector UInt8 64 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 i.val))

def HashDigest (root : State) (msg : ByteList) :=
  (Crypto.Reference.Ed25519HashRFC.reference (hashPrefix root) msg.bytes).2

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem StagePair.hash {profile base text scopeL scopeR rootL rootR s t limit msgL msgR extentL extentR}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 144 limit)
    (imagesL : HashImages profile base text rootL) (imagesR : HashImages profile base text rootR)
    (prefL : PrefixCopied rootL s) (prefR : PrefixCopied rootR t)
    (messageL : HashMessage rootL.mem (rootL.readReg64 .x1) (rootL.sp - 128#64) msgL extentL)
    (messageR : HashMessage rootR.mem (rootR.readReg64 .x1) (rootR.sp - 128#64) msgR extentR)
    (heldL : RootRead scopeL rootL ⟨rootL.readReg64 .x1, extentL⟩)
    (heldR : RootRead scopeR rootR ⟨rootR.readReg64 .x1, extentR⟩)
    (offset : msgL.offset = msgR.offset) (count : msgL.bytes.size = msgR.bytes.size) :
    ∃ u v, Nonempty (StagePair ctx u v 164 (limit + 5 + (18000 * msgL.bytes.size + 1221171))) ∧
      digestAt u (u.sp + 384#64) = HashDigest rootL msgL ∧ digestAt v (v.sp + 384#64) = HashDigest rootR msgR ∧
      (∀ n, n + 32 ≤ 128 →
        fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) ∧
      (∀ n, n + 32 ≤ 128 →
        fieldAt v (v.sp + BitVec.ofNat 64 n) = fieldAt t (t.sp + BitVec.ofNat 64 n)) := by
  obtain ⟨a, b, ⟨d⟩, argL, argR, keepL, keepR⟩ := p.dispatch (stage := .hash) (by intro h; cases h)
  obtain ⟨pa, na, ma, da, la⟩ := hashArguments argL p.cursorL
  obtain ⟨pb, nb, mb, db, lb⟩ := hashArguments argR p.cursorR
  let left := ready ctx.left d.cursorL imagesL
    (prefixPreserved p.cursorL d.cursorL ctx.left.privateStack keepL prefL) messageL heldL pa na ma da la
  let right := ready ctx.right d.cursorR imagesR
    (prefixPreserved p.cursorR d.cursorR ctx.right.privateStack keepR prefR) messageR heldR pb nb mb db lb
  have agree : HashPublic left.call right.call := by
    change HashPublic left.call right.call
    refine ⟨⟨?_, ?_, ?_, ?_, left.words.trans right.words.symm, offset, count⟩, ?_, ?_⟩
    · exact d.sameSP
    · exact pa.trans ((congrArg (· + 448#64) d.sameSP).trans pb.symm)
    · exact na.trans nb.symm
    · exact ma.trans (ctx.agreement.message.trans mb.symm)
    · exact da.trans ((congrArg (· + 384#64) d.sameSP).trans db.symm)
    · exact la.trans lb.symm
  obtain ⟨u, v, ev, l, r, uc, vc, lu, rv, fl, fr, cost⟩ :=
    left.pair right d.cursorL d.cursorR ctx.left ctx.right agree ctx.envL ctx.envR
      d.nextLeft d.nextRight ctx.fpcrL ctx.fpcrR
  have digest {root a b : State} {scope : BorrowScope} {msg : ByteList}
      (h : HashReady profile base scope root a)
      (f : h.call.prefixBytes = hashPrefix root) (m : h.call.message = msg)
      (curA : RootCursor base scope root a 576) (curB : RootCursor base scope root b 164)
      (result : Crypto.Ed25519.Hash.ARM64.ScheduledResult h.call b) :
      digestAt b (b.sp + 384#64) = HashDigest root msg := by
    apply Vector.ext
    intro i hi
    simp only [digestAt, Vector.getElem_ofFn]
    let index : Fin 64 := ⟨i, hi⟩
    have byte := result.digest index
    rw [f, m] at byte
    rw [show h.call.cpu.readReg64 .x3 = b.sp + 384#64 from
      (congrArg (·.readReg64 .x3) h.cpu).trans (h.destination.trans (congrArg (· + 384#64) (curA.sameStack curB)))] at byte
    exact UInt8.toBitVec_inj.mp (by simpa [HashDigest, index] using byte)
  have past {scope : BorrowScope} {root before after out : State}
      (q : PreludeInput base scope root text) (st : RootCursor base scope root before 144)
      (ad : RootCursor base scope root after 576) (done : RootCursor base scope root out 164)
      (h : HashReady profile base scope root after)
      (stayed : SameCellsOn scope.protected before.mem after.mem)
      (frame : ∀ addr, scope.protected addr → ¬(Crypto.Ed25519.Hash.ARM64.hashScope h.call).exclusive addr →
        out.mem.cells addr = after.mem.cells addr)
      (n : Nat) (fit : n + 32 ≤ 128) :
      fieldAt out (out.sp + BitVec.ofNat 64 n) = fieldAt before (before.sp + BitVec.ofNat 64 n) := by
    rw [done.sameStack st]
    apply Crypto.Ed25519.FePow.ARM64.field_eq_of_cells
    intro i
    let addr := before.sp + BitVec.ofNat 64 n + BitVec.ofNat 64 i.val
    have slotFit : 1216 + n + 32 ≤ 1920 := by omega
    have valid : (slot before n 32).Valid := rootSlice st.sp n 32 ▸ (st.stack.slice _ _ slotFit).1
    have hit : (slot before n 32).Contains addr := caller_region_contains_offset _ valid i.val i.isLt
    have protectedByte := st.slotProtected slotFit q.privateStack addr hit
    refine (frame addr protectedByte ?_).trans ((stayed addr protectedByte).symm)
    have source : (Crypto.HMACSHA256.regionSlice (localFrame root.sp) (1216 + n) 32).Contains addr := by
      rw [rootSlice st.sp n 32]
      exact hit
    have frameValid := Crypto.HMACSHA256.stackRegion_valid root.sp 1920 ad.stack.space
    intro exclusive
    change (Crypto.Ed25519.Hash.ARM64.openingFrame h.call.cpu).Contains addr ∨
      (⟨h.call.cpu.readReg64 .x3, 64⟩ : Region).Contains addr at exclusive
    rw [h.cpu] at exclusive
    rcases exclusive with localHit | digestHit
    · have eq : Crypto.HMACSHA256.regionSlice (localFrame root.sp) 128 1088 =
          Crypto.Ed25519.Hash.ARM64.openingFrame after := childSlice ad.sp (n := 1088) (by decide)
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ frameValid (by omega)
        (by change _ ≤ 1920; omega) addr ⟨eq ▸ localHit, source⟩
    · have eq : Crypto.HMACSHA256.regionSlice (localFrame root.sp) 1600 64 =
          (⟨after.readReg64 .x3, 64⟩ : Region) := by rw [rootSlice ad.sp 384 64, slot, h.destination]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ frameValid (by omega)
        (by change _ ≤ 1920; decide) addr ⟨source, eq ▸ digestHit⟩
  exact ⟨u, v, ⟨d.append l r uc vc cost⟩, digest left rfl rfl d.cursorL uc lu,
    digest right rfl rfl d.cursorR vc rv, past ctx.left p.cursorL d.cursorL uc left keepL fl,
    past ctx.right p.cursorR d.cursorR vc right keepR fr⟩

end Crypto.Ed25519.Verify.ARM64
