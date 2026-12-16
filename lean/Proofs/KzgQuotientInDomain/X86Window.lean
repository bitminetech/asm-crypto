import Proofs.KzgQuotientInDomain.X86Admission
import Proofs.KzgQuotientInDomain.Window
import Proofs.KzgBatchInverse.X86Local

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

def limited (f : Stack) (r : BatchInverse.Request) (auth : Authority) : Authority where
  readable := auth.readable
  writable p := auth.writable p ∧ (f.area.Contains p ∨ r.dest.Contains p)
  executable := auth.executable

def masked (d : BatchInverse.X86_64.Context) : BatchInverse.X86_64.Context :=
  ⟨d.entry,d.adx,limited d.frame d.req d.auth⟩

variable {d : BatchInverse.X86_64.Context}

theorem masked_tables (h : BatchInverse.X86_64.Ready d d.entry) :
    BatchInverse.X86_64.Inversion.Constants d.frame d.inv (masked d).auth (masked d).entry := by
  have u := h.tables
  exact {
    invCode := u.invCode
    invExec := u.invExec
    invExtent := u.invExtent
    invAway := u.invAway
    code := u.code
    codeExtent := u.codeExtent
    codeAccess := u.codeAccess
    product := u.product
    productExtent := u.productExtent
    productAccess := u.productAccess
    oneExtent := u.oneExtent
    oneRead := u.oneRead
    oneMatch := u.oneMatch
    expExtent := u.expExtent
    expRead := u.expRead
    poolExtent := u.poolExtent
    poolRead := u.poolRead
    modulusMatches := u.modulusMatches
    inverseMatches := u.inverseMatches
    codeAway := u.codeAway
    mulAway := u.mulAway
    poolAway := u.poolAway
    oneAway := u.oneAway
    expAway := u.expAway
    literal := u.literal
  }

theorem masked_ready (h : BatchInverse.X86_64.Ready d d.entry) :
    BatchInverse.X86_64.Ready (masked d) (masked d).entry := by
  exact ⟨h.layout,masked_tables h,h.apart,h.code,
    ⟨h.rights.code,fun p ex wr => h.rights.separate p ex wr.1⟩,
    h.read,fun p hp => ⟨(h.write p hp).1,(h.write p hp).2,hp⟩,h.pool⟩

end Crypto.Kzg.QuotientInDomain.X86_64
