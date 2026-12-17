import Proofs.KzgComputeCellsAndKzgProofs.X86Mount
import Proofs.KzgFk20.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val canonical)
open Crypto.Kzg.Fk20.X86_64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size} {st : TrustedSetup} {w : Session} {b : Bool}


open Crypto.Kzg.Fk20.X86_64.Session (Installed Protected Boundary Admission Initial borrow)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Kzg.Fft (Canonical)

namespace Library
variable (lib : Library c st) (h : AtCall c u) (args : Fk20Args base s u size)
  (intact : Intact c u) (coeff : Canonical (buffers s size).poly (Crypto.X86_64.byteView u.mem) 4096)

include args in
theorem start : (lib.world h.fit).Initial false (borrow (retained c) (lib.world h.fit) u) := by
  let w := lib.world h.fit
  have q : Site c w := lib.site h.fit
  have installed : Installed (retained c) w false u := lib.loaded _ u h.fixed args.stack
  have wrap := (installed.wrapper u (fun _ _ _ _ => rfl)).2
  have route := q.route h.fit
  obtain ⟨req,stk⟩ := q.adapt args
  refine ⟨args.pc,stk,req,h.live,wrap.code,wrap.rights,?_,?_⟩
  · intro p hp
    have seen := installed.protected p hp
    have right := c.readable p (route.protects p seen)
    exact ⟨right.1,right.2,seen⟩
  · intro p hp
    have right := c.writable p (route.exclusive p hp)
    exact ⟨right.1,right.2,hp⟩

include args intact coeff in
theorem admission : Admission (retained c) (lib.world h.fit) false st u := by
  let w := lib.world h.fit
  have q : Site c w := lib.site h.fit
  have entry := lib.start h args
  have installed : Installed (retained c) w false u := lib.loaded _ u h.fixed args.stack
  refine ⟨installed,⟨intact.setup h.fit lib.setup,coeff⟩,entry,?_⟩
  have link (i : Nat) (hi : i < 8) :
      (w.area (retained c)).shared (u.regs.get .rsp + BitVec.ofNat 64 i) :=
    .inr ⟨_,installed.link,Crypto.ARM64.Imported.caller_region_contains_offset _ installed.linkValid i hi⟩
  refine ⟨h.link,?_,?_⟩
  · intro i hi
    have hit := link i hi
    have got := c.readable _ ((q.route h.fit).protects _ (.inl hit))
    exact ⟨got.1,got.2,.inl hit⟩
  · intro i hi write
    exact installed.separate _ (link i hi) write.2

def child (lib : Library c st) (h : AtCall c u) (args : Fk20Args base s u size)
    (intact : Intact c u) (coeff : Canonical (buffers s size).poly (Crypto.X86_64.byteView u.mem) 4096) :
    Crypto.Kzg.Fk20.X86_64.Call (fk20Base base) := by
  let w := lib.world h.fit
  have loaded : Installed (retained c) w false u := lib.loaded _ u h.fixed args.stack
  have held := lib.code h.fit
  refine ⟨u,w,false,retained c,st,rfl,lib.admission h args intact coeff,?_,held⟩
  exact ⟨loaded.separate,Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict_scoped _ _,held.main⟩

end Library
#print axioms Library.child

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
