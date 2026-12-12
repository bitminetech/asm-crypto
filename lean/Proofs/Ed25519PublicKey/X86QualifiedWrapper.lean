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

end Crypto.Ed25519.PublicKey.X86_64.Qualified
