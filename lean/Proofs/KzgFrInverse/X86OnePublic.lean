import Proofs.KzgFrInverse.X86OneGrants

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (localAccesses)

private theorem public_one_word (off : Val) (len : Nat) {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents (copyOneWord off len) s = publicEvents (copyOneWord off len) t := by
  let load : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩
  let store : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := off}) (.reg .rax), len⟩
  have facts (u : Cpu) (live : u.ms = none) :
      publicEvents (copyOneWord off len) u =
        [(u.rip, load, [(⟨false, u.regs.get .rcx + off, 8⟩ : DataAccess)]),
         (u.rip + BitVec.ofNat 64 len, store, [(⟨true, u.regs.get .rdx + off, 8⟩ : DataAccess)])] := by
    change [(u.rip, load, (localAccesses u load).getD []),
      ((step load u).rip, store, (localAccesses (step load u) store).getD [])] = _
    have loadSeen : localAccesses u load = some [OneAccess u off false] := one_load_seen u off len
    have storeSeen : localAccesses (step load u) store = some [OneAccess (step load u) off true] := one_store_seen _ off len
    have effects := one_load_public u off len live
    rw [loadSeen, storeSeen]
    simp only [OneAccess, Option.getD_some, if_true, Bool.false_eq_true, if_false]
    rw [show (step load u).rip = _ from effects.1, show (step load u).regs.get .rdx = _ from effects.2]
  rw [facts s liveS, facts t liveT, pc, src, dst]

private def oneSites : List (Val × Nat) := [(0, 3), (8, 4), (16, 4), (24, 4)]

theorem copy_one_public {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents copyOne s = publicEvents copyOne t := by
  have general (entries : List (Val × Nat)) (s t : Cpu) (liveS : s.ms = none) (liveT : t.ms = none)
      (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
      publicEvents (entries.flatMap (fun (off, length) => copyOneWord off length)) s =
        publicEvents (entries.flatMap (fun (off, length) => copyOneWord off length)) t := by
    induction entries generalizing s t with
    | nil => rfl
    | cons site tail ih =>
      obtain ⟨off, width⟩ := site
      simp only [List.flatMap_cons, publicEvents_append, literal_copy_effect s off width liveS,
        literal_copy_effect t off width liveT]
      have a := literal_copy_cursors s off width
      have b := literal_copy_cursors t off width
      have tail := ih _ _ (a.2.2.trans liveS) (b.2.2.trans liveT)
        (congrArg (· + BitVec.ofNat 64 (2 * width)) pc)
        (a.1.trans (src.trans b.1.symm)) (a.2.1.trans (dst.trans b.2.1.symm))
      exact congrArg₂ List.append (public_one_word off width liveS liveT pc src dst) tail
  exact general oneSites s t liveS liveT pc src dst

end Crypto.Kzg.FrInverse.X86_64
