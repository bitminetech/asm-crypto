import Proofs.Ed25519PublicKey.X86CallerPointLoop

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (address_delta)

private def roundAuthority (auth : Authority) (start : Cpu) : Authority :=
  {auth with writable := fun p => auth.writable p ∧ (p - pointRoundStackFloor start).toNat < 976}

private theorem restrictRoundCode {auth start image base} (source : CodeAuthority image base auth) :
    CodeAuthority image base (roundAuthority auth start) :=
  ⟨source.code, fun p x w => source.separate p x w.1⟩

private theorem restrictRoundImages {windows root auth s} (source : CallerRoundImages windows root auth s) :
    CallerRoundImages windows root (roundAuthority auth s) s :=
  ⟨source.pointText, restrictRoundCode source.pointCode,
    fun op => ⟨(source.cores op).text, restrictRoundCode (source.cores op).code, (source.cores op).fields,
      fun f => restrictRoundCode ((source.cores op).fieldCode f)⟩⟩

private theorem restrictRoundStack {auth s} (source : PointRoundStack auth s) :
    PointRoundStack (roundAuthority auth s) s := by
  refine ⟨source.read, ?_⟩
  intro j fit
  have granted := source.write j fit
  refine ⟨granted.1, granted.2, ?_⟩
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fit

private theorem restrictRoundCoefficient {base auth s} (source : PointRoundCoefficient .addition base auth s) :
    PointRoundCoefficient .addition base (roundAuthority auth s) s :=
  ⟨source.bytes, source.scratch, source.link⟩

set_option maxRecDepth 8192 in
theorem callerPointLoop_keepsExterior {windows root auth s}
    (initial : PointLoopStart (imageBase windows root .pointMul) (mulEntered s))
    (images : CallerRoundImages windows root auth (mulEntered s))
    (frame : PointRoundStack auth (mulEntered s))
    (scalar : FieldReadBytes auth ((mulEntered s).regs.get .rbp) 32)
    (coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth (mulEntered s))
    (n : Nat) (fit : n ≤ 256) (p : Val) (outside : 976 ≤ (p - pointRoundStackFloor (mulEntered s)).toNat) :
    (mulPrefix s n).mem.read p = (mulEntered s).mem.read p := by
  have run := callerPointLoop_fromStart initial (restrictRoundImages images) (restrictRoundStack frame)
    scalar (restrictRoundCoefficient coeff) n fit
  obtain ⟨_, trace⟩ := run.native
  exact trace.keepsReadOnly p (fun w => (Nat.not_lt_of_ge outside) w.2)

theorem callerPointDouble_keepsExterior {windows root auth s}
    (images : CallerRoundImages windows root auth s) (frame : PointRoundStack auth s)
    (live : s.ms = none) (pc : s.rip = imageBase windows root .pointMul + 363#64)
    (p : Val) (outside : 976 ≤ (p - pointRoundStackFloor s).toNat) :
    (mulDoubled s).mem.read p = s.mem.read p := by
  have empty : PointRoundCoefficient .doubling (imageBase windows root .pointMul) (roundAuthority auth s) s :=
    ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  obtain ⟨_, proof⟩ := callerRoundCore_linked (op := .doubling) (restrictRoundImages images)
    (restrictRoundStack frame) live pc empty
  obtain ⟨_, trace⟩ := proof.trace
  exact trace.keepsReadOnly p (fun w => (Nat.not_lt_of_ge outside) w.2)

theorem callerPointCores_keepsExterior {windows root auth s}
    (images : CallerRoundImages windows root auth s) (frame : PointRoundStack auth s)
    (live : s.ms = none) (pc : s.rip = imageBase windows root .pointMul + 363#64)
    (i : Fin 256) (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s)
    (p : Val) (outside : 976 ≤ (p - pointRoundStackFloor s).toNat) :
    (mulAdded s).mem.read p = s.mem.read p := by
  have proof := callerPointRound_cores i (restrictRoundImages images) (restrictRoundStack frame)
    live pc count (restrictRoundCoefficient coeff)
  obtain ⟨_, trace⟩ := proof.path
  exact trace.keepsReadOnly p (fun w => (Nat.not_lt_of_ge outside) w.2)

end Crypto.Ed25519.PublicKey.X86_64
