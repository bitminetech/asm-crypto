import Proofs.BlsG1InSubgroup.X86FieldPlacement

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 16000

private theorem checked_byte {r : Region} {a : Authority} (valid : r.Valid) (write : Bool)
    (bound : ∀ p, r.Contains p → canonical p = true ∧ (if write then a.writable else a.readable) p)
    (j : Nat) (inside : j < r.bytes) :
    canonical (r.base + BitVec.ofNat 64 j) = true ∧
      (if write then a.writable else a.readable) (r.base + BitVec.ofNat 64 j) :=
  bound _ (caller_region_contains_offset _ valid j inside)

namespace StandardMul

open Crypto.BlsFpMul.X86_64.StandardCall

theorem of_parent {base : Val} (c : Invocation false base) {s : Cpu}
    (p : FieldPlacement c.clipped s) (pool : (mulPool false base).Valid)
    (input : Inputs s (mulBase base))
    (image : loaded ((linkedFamily false base).bytes .mulStandard) (mulBase base) s) :
    Ready base c.clipped s := by
  have rights := c.code_rights .mulStandard
  refine ⟨image,⟨rights.code,rights.separate⟩,input,?_,p.spillValid,p.outputValid,p.outputApart,p.link⟩
  have readScratch (j : Nat) (fit : j < 56) : canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable (savedBase s + BitVec.ofNat 64 j) :=
    checked_byte p.spillValid false p.spillRead j (by change j < 64; omega)
  have writeScratch (j : Nat) (fit : j < 56) : canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      c.clipped.writable (savedBase s + BitVec.ofNat 64 j) :=
    checked_byte p.spillValid true p.spillWrite j (by change j < 64; omega)
  have readLink (j : Nat) (fit : j < 8) : canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable (s.regs.get .rsp + BitVec.ofNat 64 j) :=
    checked_byte p.linkValid false p.linkRead j fit
  have readPool (j : Nat) (fit : j < 56) :
      canonical ((mulPool false base).base + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable ((mulPool false base).base + BitVec.ofNat 64 j) :=
    checked_byte pool false (fun p h => c.literal_read p (.inr (.inr (.inl h)))) j fit
  refine ⟨window_permitted false (checked_byte p.leftValid false p.leftRead),
    window_permitted false (checked_byte p.rightValid false p.rightRead),
    window_permitted true (checked_byte p.outputValid true p.outputWrite),
    fun off fits => window_permitted false readScratch off 8 fits,
    fun off fits => window_permitted true writeScratch off 8 fits,?_,?_⟩
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using window_permitted false readLink 0 8 (by decide)
  · intro off width lower upper
    let start := Crypto.BlsFpMul.Standard.x86ModulusOffset
    have offEq : off = start + (off-start) := by change start ≤ off at lower; omega
    have addr : mulBase base + BitVec.ofNat 64 off =
        (mulPool false base).base + BitVec.ofNat 64 (off-start) := by
      conv => lhs; rw [offEq,BitVec.ofNat_add,← BitVec.add_assoc]
      rfl
    rw [addr]
    apply window_permitted false readPool (off-start) width
    change off + width ≤ start+56 at upper
    change start ≤ off at lower
    omega

#print axioms of_parent
end StandardMul

namespace ADXMul

open Crypto.BlsFpMul.X86_64.ADX

theorem of_parent {base : Val} (c : Invocation true base) {s : Cpu}
    (p : FieldPlacement c.clipped s) (pool : (mulPool true base).Valid)
    (input : Inputs s (mulBase base))
    (image : loaded ((linkedFamily true base).bytes .mulADX) (mulBase base) s) :
    Ready base c.clipped s := by
  have rights := c.code_rights .mulADX
  refine ⟨image,⟨rights.code,rights.separate⟩,input,?_,p.spillValid,p.outputValid,p.outputApart,p.link⟩
  have readScratch (j : Nat) (fit : j < 56) : canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable (savedBase s + BitVec.ofNat 64 j) :=
    checked_byte p.spillValid false p.spillRead j (by change j < 64; omega)
  have writeScratch (j : Nat) (fit : j < 56) : canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      c.clipped.writable (savedBase s + BitVec.ofNat 64 j) :=
    checked_byte p.spillValid true p.spillWrite j (by change j < 64; omega)
  have readLink (j : Nat) (fit : j < 8) : canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable (s.regs.get .rsp + BitVec.ofNat 64 j) :=
    checked_byte p.linkValid false p.linkRead j fit
  have readPool (j : Nat) (fit : j < 56) :
      canonical ((mulPool true base).base + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable ((mulPool true base).base + BitVec.ofNat 64 j) :=
    checked_byte pool false (fun p h => c.literal_read p (.inr (.inr (.inl h)))) j fit
  refine ⟨window_permitted false (checked_byte p.leftValid false p.leftRead),
    window_permitted false (checked_byte p.rightValid false p.rightRead),
    window_permitted true (checked_byte p.outputValid true p.outputWrite),
    fun off fits => window_permitted false readScratch off 8 fits,
    fun off fits => window_permitted true writeScratch off 8 fits,?_,?_⟩
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using window_permitted false readLink 0 8 (by decide)
  · intro off width lower upper
    let start := Crypto.BlsFpMul.Standard.x86ADXModulusOffset
    have offEq : off = start + (off-start) := by change start ≤ off at lower; omega
    have addr : mulBase base + BitVec.ofNat 64 off =
        (mulPool true base).base + BitVec.ofNat 64 (off-start) := by
      conv => lhs; rw [offEq,BitVec.ofNat_add,← BitVec.add_assoc]
      rfl
    rw [addr]
    apply window_permitted false readPool (off-start) width
    change off + width ≤ start+56 at upper
    change start ≤ off at lower
    omega

#print axioms of_parent
end ADXMul

namespace Add

open Crypto.BlsFpAdd.X86_64.Standard

theorem of_parent {adx : Bool} {base : Val} (c : Invocation adx base) {s : Cpu}
    (p : FieldPlacement c.clipped s) (pool : (addPool base).Valid)
    (pc : s.rip = addBase base) (live : s.ms = none)
    (boundary : Boundary (execute entryMoves s))
    (image : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (addBase base) s) :
    Ready base c.clipped s := by
  have rights := c.code_rights .add
  exact ⟨pc,live,image,⟨rights.code,rights.separate⟩,⟨rights.code,
    checked_byte p.leftValid false p.leftRead,checked_byte p.rightValid false p.rightRead,
    checked_byte pool false (fun p h => c.literal_read p (.inr (.inr (.inr (.inl h))))),
    checked_byte p.outputValid true p.outputWrite,checked_byte p.outputValid false p.outputRead,
    checked_byte p.linkValid false p.linkRead⟩,boundary⟩

#print axioms of_parent
end Add

end Crypto.BlsG1InSubgroup.X86_64
