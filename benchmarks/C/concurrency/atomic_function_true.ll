; ModuleID = 'atomic_function_true.c'
source_filename = "atomic_function_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local void @__VERIFIER_atomic_inc() #0 !dbg !15 {
  %1 = load i32, ptr @x, align 4, !dbg !18
  %2 = add nsw i32 %1, 1, !dbg !19
  store i32 %2, ptr @x, align 4, !dbg !20
  ret void, !dbg !21
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @inc(ptr noundef %0) #0 !dbg !22 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
  call void @__VERIFIER_atomic_inc(), !dbg !29
  ret ptr null, !dbg !30
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !31 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !34, !DIExpression(), !38)
    #dbg_declare(ptr %3, !39, !DIExpression(), !40)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !41
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !42
  %6 = load i32, ptr %2, align 4, !dbg !43
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !44
  %8 = load i32, ptr %3, align 4, !dbg !45
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !46
  %10 = load i32, ptr @x, align 4, !dbg !47
  %11 = icmp ne i32 %10, 2, !dbg !49
  br i1 %11, label %12, label %13, !dbg !50

12:                                               ; preds = %0
  call void @reach_error(), !dbg !51
  br label %13, !dbg !51

13:                                               ; preds = %12, %0
  ret i32 0, !dbg !52
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 5, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (6ubuntu3)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "atomic_function_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "167640e6433bf0ea4c9489dfab565ecf")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.7 (6ubuntu3)"}
!15 = distinct !DISubprogram(name: "__VERIFIER_atomic_inc", scope: !3, file: !3, line: 6, type: !16, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!16 = !DISubroutineType(types: !17)
!17 = !{null}
!18 = !DILocation(line: 6, column: 40, scope: !15)
!19 = !DILocation(line: 6, column: 42, scope: !15)
!20 = !DILocation(line: 6, column: 38, scope: !15)
!21 = !DILocation(line: 6, column: 47, scope: !15)
!22 = distinct !DISubprogram(name: "inc", scope: !3, file: !3, line: 7, type: !23, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!23 = !DISubroutineType(types: !24)
!24 = !{!25, !25}
!25 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!26 = !{}
!27 = !DILocalVariable(name: "a", arg: 1, scope: !22, file: !3, line: 7, type: !25)
!28 = !DILocation(line: 7, column: 17, scope: !22)
!29 = !DILocation(line: 7, column: 22, scope: !22)
!30 = !DILocation(line: 7, column: 47, scope: !22)
!31 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 8, type: !32, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!32 = !DISubroutineType(types: !33)
!33 = !{!5}
!34 = !DILocalVariable(name: "t1", scope: !31, file: !3, line: 9, type: !35)
!35 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !36, line: 27, baseType: !37)
!36 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8e06fe5d0f3f3d4ee6a7a8929dd2b809")
!37 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!38 = !DILocation(line: 9, column: 13, scope: !31)
!39 = !DILocalVariable(name: "t2", scope: !31, file: !3, line: 9, type: !35)
!40 = !DILocation(line: 9, column: 17, scope: !31)
!41 = !DILocation(line: 10, column: 3, scope: !31)
!42 = !DILocation(line: 11, column: 3, scope: !31)
!43 = !DILocation(line: 12, column: 16, scope: !31)
!44 = !DILocation(line: 12, column: 3, scope: !31)
!45 = !DILocation(line: 13, column: 16, scope: !31)
!46 = !DILocation(line: 13, column: 3, scope: !31)
!47 = !DILocation(line: 14, column: 7, scope: !48)
!48 = distinct !DILexicalBlock(scope: !31, file: !3, line: 14, column: 7)
!49 = !DILocation(line: 14, column: 9, scope: !48)
!50 = !DILocation(line: 14, column: 7, scope: !31)
!51 = !DILocation(line: 14, column: 15, scope: !48)
!52 = !DILocation(line: 15, column: 3, scope: !31)
