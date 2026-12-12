import Proofs.Ed25519PublicKey.X86QualifiedMemory
import Proofs.Ed25519PublicKey.X86FragmentFromText
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Environment Event ReportedAccess)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (MachineSeedPath SeedCallPlacement seedCall seedCallAccess)
open Crypto.Keccak256 (byteLength)

structure WrapperText (base : Val) (s : Cpu) (auth : Authority) : Prop where
  valid : (wrapperRegion base).Valid
  loaded : loaded entryImage base s
  exec : ∀ p, (wrapperRegion base).Contains p → auth.executable p

def wrapperAuthority (profile : LinkProfile) (base : Val) (root : Cpu) (auth : Authority) : Authority where
  readable p := (scope profile base root).protected p ∧ auth.readable p
  writable p := (scope profile base root).exclusive p ∧ auth.writable p
  executable p := (wrapperRegion base).Contains p ∧ auth.executable p

theorem wrapperRights {profile base root auth} :
    ScopedAuthority (scope profile base root) (wrapperAuthority profile base root auth) :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => .inl (.inl h.1)⟩

private theorem wrapperCode {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) :
    CodeAuthority entryImage base (wrapperAuthority profile base root auth) := by
  refine ⟨?_, fun p e w => layout.separate p (.inl e.1) w.1⟩
  intro i fit
  have held := caller_region_contains_offset (wrapperRegion base) text.valid i fit
  exact ⟨layout.canonical _ (.inl (.inl held)), held, text.exec _ held⟩

private theorem stackByte {profile base root auth} (layout : Layout profile base root auth) {depth j : Nat}
    (fits : depth ≤ 1416) (within : j < depth) :
    (rootFrame root).Contains (root.regs.get .rsp - BitVec.ofNat 64 depth + BitVec.ofNat 64 j) := by
  have off : 1416 - depth + j < 1416 := by omega
  have adjust : root.regs.get .rsp - BitVec.ofNat 64 depth + BitVec.ofNat 64 j =
      (rootFrame root).base + BitVec.ofNat 64 (1416 - depth + j) := by
    unfold rootFrame Crypto.HMACSHA256.stackRegion
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have sum : (1416#64 : Val) = BitVec.ofNat 64 depth + BitVec.ofNat 64 (1416 - depth) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
    rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [adjust]
  exact caller_region_contains_offset (rootFrame root) (stackRegion_valid _ _ layout.stackSpace) _ off

theorem saveReplay {profile base root auth} (layout : Layout profile base root auth)
    (text : WrapperText base root auth) (entry : root.rip = base) (live : root.ms = none) :
    ∃ events, CallerReplay base (wrapperAuthority profile base root auth) root events (savedCaller root) := by
  let localAuth := wrapperAuthority profile base root auth
  have slots (i : Nat) (fit : i < 6) (p : Val)
      (byte : DataByte ⟨true, root.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p) :
      canonical p = true ∧ localAuth.writable p := by
    obtain ⟨j, hj, rfl⟩ := byte
    have lt : j < 8 := hj
    have held := stackByte layout (depth := 8 * (i + 1)) (j := j) (by omega) (by omega)
    exact ⟨layout.canonical _ (.inr (.inl held)), .inl held, layout.writeStack _ held⟩
  have data := callerEnter_granted 200#64 7 live slots
  have checked : checkedFragment decode entryImage 0 save = true := by decide +kernel
  have pc : root.rip = base + BitVec.ofNat 64 0 := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have placement := fragmentPlacement_fromText checked pc text.loaded (wrapperCode layout text)
    data (saved_caller_effect root live).1
  obtain ⟨_, events, ran⟩ := MachineSeedPath.fragment placement
  exact ⟨events, CallerReplay.scalar ran⟩

theorem callPlacement {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) {off : Nat} {disp : Val} (fit : off + 5 ≤ 89)
    (site : current.rip = base + BitVec.ofNat 64 off) (live : current.ms = none)
    (stack : current.regs.get .rsp = root.regs.get .rsp - 248#64)
    (target : canonical (current.rip + 5#64 + disp) = true) :
    SeedCallPlacement entryImage base (wrapperAuthority profile base root auth) current off disp := by
  refine ⟨site, text.loaded, live, ⟨?_, ?_⟩, target⟩
  · rintro p ⟨j, small, rfl⟩
    change j < 5 at small
    rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (wrapperCode layout text).code _ (by change off + j < 89; omega)
  · intro a present p byte
    rw [seedCallAccess, List.mem_singleton] at present
    subst a
    obtain ⟨j, small, rfl⟩ := byte
    change j < 8 at small
    change canonical (current.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    rw [stack, BitVec.sub_sub]
    have held := stackByte layout (depth := 256) (j := j) (by decide) (by omega)
    exact ⟨layout.canonical _ (.inr (.inl held)), .inl held, layout.writeStack _ held⟩

theorem Scheduled.widen {profile base source target sc} {env : Environment sc} {tick s events out}
    (ran : Scheduled profile base source env tick s events out)
    (read : ∀ p, source.readable p → target.readable p)
    (write : ∀ p, source.writable p → target.writable p)
    (exec : ∀ p, source.executable p → target.executable p) :
    Scheduled profile base target env tick s events out := by
  induction ran with
  | nil => exact .nil _ _
  | step fetched form allowed owned rest ih =>
    refine .step fetched form ⟨fun p h => ⟨(allowed.1 p h).1, exec _ (allowed.1 p h).2⟩, ?_⟩ owned ih
    intro a seen p hit
    have permitted := allowed.2 a seen p hit
    refine ⟨permitted.1, ?_⟩
    by_cases h : a.write = true
    · simpa only [if_pos h] using write _ (by simpa only [if_pos h] using permitted.2)
    · simpa only [if_neg h] using read _ (by simpa only [if_neg h] using permitted.2)

theorem CallerReplay.runInCaller {profile base root auth s events out}
    (path : CallerReplay base (wrapperAuthority profile base root auth) s events out)
    (text : WrapperText base s auth)
    (env : Environment (scope profile base root)) (tick : Nat) :
    ∃ final, Scheduled profile base auth env tick s events final ∧
      final.rip = out.rip ∧ final.regs = out.regs ∧ final.ms = out.ms ∧
      KeepsBorrowed (scope profile base root) out.mem.read final.mem.read := by
  have code (j : Nat) (bound : j < byteLength entryImage) :
      (scope profile base root).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset (wrapperRegion base) text.valid j bound))
  obtain ⟨memory, ran, kept⟩ := path.schedule (profile := profile) wrapperRights code env tick s.mem (KeepsBorrowed.refl _ _)
  have original : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [original] at ran
  exact ⟨_, ran.widen (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2), rfl, rfl, rfl, kept⟩

theorem Scheduled.owns {profile base auth sc} {env : Environment sc} {tick s events out}
    (ran : Scheduled profile base auth env tick s events out) :
    ∀ e ∈ events, CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction ran with
  | nil => simp
  | step fetched form allowed owned rest ih =>
    intro e found
    obtain rfl | h := List.mem_cons.mp found
    · exact owned
    · exact ih e h

theorem Scheduled.keepsShared {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) {p : Val} (held : (scope profile base root).shared p) :
    out.mem.read p = s.mem.read p :=
  ran.keepsCells p (.inl held) (fun e h wrote => layout.separate p held ((ran.owns e h).2.1 p wrote))

theorem WrapperText.advance {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (text : WrapperText base s auth)
    (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) : WrapperText base out auth := by
  refine ⟨text.valid, ?_, text.exec⟩
  intro j h
  exact (congrArg UInt8.ofBitVec (ran.keepsShared layout (.inl
    (caller_region_contains_offset (wrapperRegion base) text.valid j h)))).trans (text.loaded j h)

theorem WrapperText.scalarReplay {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) {off : Nat} {code : List Instr}
    (atPC : current.rip = base + BitVec.ofNat 64 off)
    (checked : checkedFragment decode entryImage off code = true)
    (data : observedDataGrants (wrapperAuthority profile base root auth) code current)
    (alive : (Crypto.ChaCha20.X86_64.execute code current).ms = none) :
    ∃ events, CallerReplay base (wrapperAuthority profile base root auth) current events
      (Crypto.ChaCha20.X86_64.execute code current) := by
  have placement := fragmentPlacement_fromText checked atPC text.loaded (wrapperCode layout text) data alive
  obtain ⟨_, events, ran⟩ := MachineSeedPath.fragment placement
  exact ⟨events, CallerReplay.scalar ran⟩

theorem WrapperText.expandNop {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) (pc : current.rip = base + 20#64) (live : current.ms = none) :
    CallerReplay base (wrapperAuthority profile base root auth) current [(current.rip, nop, [])]
      {current with rip := current.rip + 3#64} := by
  apply CallerReplay.expandNop pc text.loaded live
  refine ⟨?_, by simp⟩
  rintro p ⟨j, fit, rfl⟩
  change j < 3 at fit
  rw [pc, BitVec.add_assoc, ← show BitVec.ofNat 64 20 = 20#64 from rfl, ← BitVec.ofNat_add]
  exact (wrapperCode layout text).code _ (by change 20 + j < 89; omega)

end Crypto.Ed25519.PublicKey.X86_64.Qualified
