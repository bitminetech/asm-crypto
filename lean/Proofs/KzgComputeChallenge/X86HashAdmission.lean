import Proofs.KzgComputeChallenge.X86HashEntry

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)

structure ComputeImage (image : Image) (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  baseAligned : base.toNat % 16 = 0
  execute : ∀ r ∈ [codeRegion image base, hashRegion image base,
    Crypto.Kzg.FrFromDigest.X86_64.codeRegion (callTarget image base false),
    Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion (callTarget image base false)],
    ∀ p, r.Contains p → authority.executable p
  loaded : loaded (chunks image) base cpu
  hashLoaded : HashLoaded image base cpu
  domainLow : cpu.mem.readSize .q (domainBase base) = domainLowWord
  domainHigh : cpu.mem.readSize .q (domainBase base + 8#64) = domainHighWord
  digestImage : Digest.Loaded (callTarget image base false) cpu
  radixAlign : (Crypto.Kzg.FrFromDigest.X86_64.radixRegion (callTarget image base false)).base.toNat % 8 = 0
  poolAlign : (Crypto.Kzg.FrFromDigest.X86_64.constantsRegion (callTarget image base false)).base.toNat % 8 = 0

end Crypto.Kzg.Challenge.X86_64

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

variable {image : HashImage}

open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority clipped_scoped)

def hashAuthority (image : HashImage) (c : Invocation rom profile base s size) (u : Cpu) :=
  let sc := Crypto.Kzg.Challenge.X86_64.scope image (hashBase base) u
  clippedAuthority c.authority sc sc.protected

structure HashLoad (image : HashImage) (c : Invocation rom profile base s size) : Prop where
  covered : CoversHash rom image base
  readonly : ∀ p, c.authority.executable p → ¬c.authority.writable p
  direction : s.flags.df = false
  feature : image.accelerated = profile.adx
  target : X86.canonical (hashBase base) = true
  placed : ∀ u, SameImage rom profile base s u →
    Crypto.Kzg.Challenge.X86_64.ComputeImage image (hashBase base) u c.authority

variable (load : HashLoad image c) (a : Hashing c u)

noncomputable def hashInput (load : HashLoad image c) (a : Hashing c u) :
    Crypto.Kzg.Challenge.X86_64.FullInvocation image (hashBase base) := by
  have img := load.placed u a.call.fixed
  have route := a.args.delegate a.call load.covered
  have direction : u.flags.df = s.flags.df := congrArg (fun p => p.2.2.2.2) a.anchor.platform
  refine {
    cpu := u
    blob := inputBlob s
    commitment := commitment s
    pc := a.args.pc
    stackAligned := a.call.align
    availableStack := Nat.le_trans (by decide) a.call.room
    returnCanonical := a.call.link
    aligned := a.args.aligned a.call
    valid := a.args.valid a.call load.covered
    borrow := a.args.borrow a.call load.covered
    resultWork := a.args.digest_work a.call
    stackResult := a.args.stack_digest a.call
    stackWork := a.args.stack_work a.call
    authority := hashAuthority image c u
    direction := direction.trans load.direction
    live := a.call.live
    canonicalData := fun p hit => (c.readable p (route.protects p hit)).1
    grants := clipped_scoped _ _ _ (fun _ h => h)
    readable := fun p hit => ⟨(c.readable p (route.protects p hit)).2,hit⟩
    writable := fun p hit => ⟨(c.writable p (route.exclusive p hit)).2,hit⟩
    execute := ?_
    executableReadonly := ?_
    blobBytes := a.args.blob_bytes a.intact
    commitmentBytes := a.args.key_bytes a.intact
    enough := by rw [a.args.work,a.header];decide
    baseAligned := img.baseAligned
    loaded := img.loaded
    hashLoaded := img.hashLoaded
    domainLow := img.domainLow
    domainHigh := img.domainHigh
    digestImage := img.digestImage
    radixAlign := img.radixAlign
    poolAlign := img.poolAlign
  }
  · intro r member p hit
    refine ⟨img.execute r member p hit,.inl ⟨r,?_,hit⟩⟩
    change r ∈ _ :: _ :: _ :: _ :: _ :: _
    apply List.mem_cons_of_mem _
    apply List.mem_cons_of_mem _
    apply List.mem_cons_of_mem _
    apply List.mem_cons_of_mem _
    apply List.mem_cons_of_mem _
    exact List.mem_append_left _ member
  · intro p exec writable
    exact load.readonly p exec.1 writable.1

#print axioms hashInput
end Crypto.Kzg.ComputeChallenge.X86_64
